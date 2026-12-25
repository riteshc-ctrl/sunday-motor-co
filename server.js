'use strict';
const http=require('http'),fs=require('fs'),path=require('path'),crypto=require('crypto');
const {Pool}=require('pg');
const PORT=process.env.PORT||3000,PROD=process.env.NODE_ENV==='production';
const pool=new Pool({connectionString:process.env.DATABASE_URL,max:6});

const SCHEMA=`
CREATE TABLE IF NOT EXISTS users(id bigserial PRIMARY KEY,username text UNIQUE NOT NULL,pass text NOT NULL,created_at timestamptz NOT NULL DEFAULT now());
CREATE TABLE IF NOT EXISTS auth_tokens(hash text PRIMARY KEY,user_id bigint NOT NULL REFERENCES users(id) ON DELETE CASCADE,expires timestamptz NOT NULL);
CREATE TABLE IF NOT EXISTS items(user_id bigint NOT NULL REFERENCES users(id) ON DELETE CASCADE,id text NOT NULL,data jsonb NOT NULL,updated timestamptz NOT NULL DEFAULT now(),PRIMARY KEY(user_id,id));
CREATE TABLE IF NOT EXISTS history(id bigserial PRIMARY KEY,user_id bigint NOT NULL REFERENCES users(id) ON DELETE CASCADE,kind text NOT NULL,text text NOT NULL,ref text,detail jsonb,at timestamptz NOT NULL DEFAULT now());
CREATE INDEX IF NOT EXISTS history_user_at ON history(user_id,at DESC);
CREATE TABLE IF NOT EXISTS sessions(user_id bigint NOT NULL REFERENCES users(id) ON DELETE CASCADE,id text NOT NULL,title text NOT NULL,secs int NOT NULL,dur int NOT NULL,start_at bigint NOT NULL,end_at bigint NOT NULL,song jsonb,thumb text,mime text,video bytea,summary jsonb,PRIMARY KEY(user_id,id));
ALTER TABLE users ADD COLUMN IF NOT EXISTS cal text UNIQUE;
`;

/* ---------- helpers ---------- */
const send=(res,code,obj,extra={})=>{const b=Buffer.from(JSON.stringify(obj));res.writeHead(code,{'Content-Type':'application/json; charset=utf-8','Content-Length':b.length,'Cache-Control':'no-store',...extra});res.end(b)};
const fail=(res,code,msg)=>send(res,code,{error:msg});
function body(req,limit){return new Promise((ok,no)=>{const c=[];let n=0;req.on('data',d=>{n+=d.length;if(n>limit){no(Object.assign(new Error('too big'),{code:413}));req.destroy();return}c.push(d)});req.on('end',()=>ok(Buffer.concat(c)));req.on('error',no)})}
async function jbody(req,limit=64*1024){const b=await body(req,limit);try{const o=JSON.parse(b.toString()||'{}');if(o===null||typeof o!=='object'||Array.isArray(o))throw 0;return o}catch(e){throw Object.assign(new Error('bad json'),{code:400})}}
const cookies=req=>Object.fromEntries((req.headers.cookie||'').split(';').map(s=>s.trim().split(/=(.*)/s).slice(0,2)).filter(a=>a[0]));
const sha=s=>crypto.createHash('sha256').update(s).digest('hex');
const scrypt=(pw,salt)=>new Promise((ok,no)=>crypto.scrypt(pw,salt,64,{N:16384,r:8,p:1},(e,k)=>e?no(e):ok(k)));
async function hashPw(pw){const salt=crypto.randomBytes(16);const k=await scrypt(pw,salt);return salt.toString('hex')+':'+k.toString('hex')}
async function checkPw(pw,stored){const [s,h]=(stored||'00:00').split(':');const k=await scrypt(pw,Buffer.from(s,'hex'));const e=Buffer.from(h,'hex');return e.length===k.length&&crypto.timingSafeEqual(k,e)}
const DUMMY='00000000000000000000000000000000:'+'00'.repeat(64);
const ip=req=>String(req.headers['x-forwarded-for']||req.socket.remoteAddress||'').split(',')[0].trim();
const tries=new Map();
function limited(key){const t=tries.get(key);return t&&t.n>=8&&Date.now()-t.at<15*60e3}
function miss(key){const t=tries.get(key);if(!t||Date.now()-t.at>15*60e3)tries.set(key,{n:1,at:Date.now()});else{t.n++;t.at=Date.now()}}
setInterval(()=>{for(const [k,t] of tries)if(Date.now()-t.at>15*60e3)tries.delete(k)},600e3).unref();
const cookieFor=(tok,age)=>`sid=${tok}; Path=/; HttpOnly; SameSite=Lax; Max-Age=${age}${PROD?'; Secure':''}`;
async function startSession(res,userId){
 const tok=crypto.randomBytes(32).toString('base64url');
 await pool.query("INSERT INTO auth_tokens(hash,user_id,expires) VALUES($1,$2,now()+interval '30 days')",[sha(tok),userId]);
 return cookieFor(tok,30*86400);
}
async function who(req){
 const t=cookies(req).sid;if(!t)return null;
 const r=await pool.query('SELECT u.id,u.username FROM auth_tokens a JOIN users u ON u.id=a.user_id WHERE a.hash=$1 AND a.expires>now()',[sha(t)]);
 return r.rows[0]||null;
}
const str=(v,n)=>typeof v==='string'?v.slice(0,n):'';
const num=(v,lo,hi)=>{v=Math.round(+v);return Number.isFinite(v)?Math.min(hi,Math.max(lo,v)):lo};
const okHost=(u,hs)=>{try{const x=new URL(u);return x.protocol==='https:'&&hs.some(h=>x.hostname===h||x.hostname.endsWith('.'+h))}catch(e){return false}};
function cleanSong(s){
 if(!s||typeof s!=='object')return null;
 const preview=str(s.preview,500);if(!okHost(preview,['apple.com','mzstatic.com']))return null;
 return {title:str(s.title,120),artist:str(s.artist,120),preview,art:okHost(str(s.art,500),['mzstatic.com'])?s.art:'',url:okHost(str(s.url,500),['apple.com'])?s.url:'',start:num(s.start,0,30)};
}
const ID=/^[A-Za-z0-9_-]{1,40}$/;

/* ---------- calendar feed: a private link that Google Calendar reads by itself ---------- */
const icsText=s=>String(s).replace(/[\u0000-\u001f\u007f]+/g,' ').replace(/([\\;,])/g,'\\$1');
/* lines in this format may be at most 75 bytes long */
function fold(l){let out='',n=0;for(const ch of l){const b=Buffer.byteLength(ch);if(n+b>73){out+='\r\n ';n=1}out+=ch;n+=b}return out}
async function calendarFeed(res,tok){
 const u=await pool.query('SELECT id FROM users WHERE cal=$1',[tok]);
 if(!u.rows[0]){res.writeHead(404,{'Content-Type':'text/plain','Cache-Control':'no-store'});return res.end('Not found')}
 const r=await pool.query("SELECT id,data,updated FROM items WHERE user_id=$1 AND (data->>'type'='habit' OR (data->>'type'='rem' AND data->>'kind' IS DISTINCT FROM 'Assignment')) LIMIT 2000",[u.rows[0].id]);
 const L=['BEGIN:VCALENDAR','VERSION:2.0',"PRODID:-//Dev's Motor Co//Planner//EN",'CALSCALE:GREGORIAN','METHOD:PUBLISH',"X-WR-CALNAME:Dev's Motor Co.",'REFRESH-INTERVAL;VALUE=DURATION:PT1H','X-PUBLISHED-TTL:PT1H'];
 const stamp=t=>new Date(t).toISOString().replace(/[-:]|\.\d+/g,'');
 for(const x of r.rows){const q=x.data,habit=q.type==='habit',day=habit?(q.start||new Date(x.updated).toISOString().slice(0,10)):q.date,m=/^(\d{4})-(\d{2})-(\d{2})$/.exec(day||'');if(!m||(!habit&&q.done))continue;
  const d=new Date(Date.UTC(+m[1],m[2]-1,+m[3]));if(isNaN(d))continue;
  /* a time is saved as an exact moment by the browser, so it lands right in any time zone */
  const at=!habit&&q.time&&Number.isFinite(q.at)&&Math.abs(q.at-d)<3*864e5?q.at:null;
  L.push('BEGIN:VEVENT','UID:'+x.id+'@devs-motor-co','DTSTAMP:'+stamp(x.updated));
  if(at!==null)L.push('DTSTART:'+stamp(at),'DTEND:'+stamp(at+(q.kind==='Test'?60:30)*60000));
  else L.push('DTSTART;VALUE=DATE:'+m[1]+m[2]+m[3],'DTEND;VALUE=DATE:'+new Date(+d+864e5).toISOString().slice(0,10).replace(/-/g,''));
  if(habit)L.push('RRULE:FREQ=DAILY;INTERVAL='+num(q.len||1,1,365));
  L.push('SUMMARY:'+icsText(String(q.text||'Event').slice(0,300)),'TRANSP:'+(at!==null?'OPAQUE':'TRANSPARENT'),'END:VEVENT')}
 L.push('END:VCALENDAR');const b=Buffer.from(L.map(fold).join('\r\n')+'\r\n');
 res.writeHead(200,{'Content-Type':'text/calendar; charset=utf-8','Content-Length':b.length,'Cache-Control':'no-store','X-Content-Type-Options':'nosniff','X-Robots-Tag':'noindex'});res.end(b);
}

/* ---------- session summary ---------- */
async function summarize(uid,s,dayStart,tz){
 const during=await pool.query("SELECT kind,text,detail FROM history WHERE user_id=$1 AND at BETWEEN to_timestamp($2/1000.0) AND to_timestamp($3/1000.0) ORDER BY at",[uid,s.start_at,s.end_at+60000]);
 const today=await pool.query("SELECT kind,count(*)::int n FROM history WHERE user_id=$1 AND at>=to_timestamp($2/1000.0) GROUP BY kind",[uid,dayStart]);
 const all=await pool.query('SELECT secs,end_at FROM sessions WHERE user_id=$1',[uid]);
 const dayOf=ms=>Math.floor((ms-tz*60000)/864e5),days=new Set(all.rows.map(r=>dayOf(+r.end_at)));
 let streak=0,d=dayOf(Date.now());if(!days.has(d))d--;while(days.has(d)){streak++;d--}
 const tdy=all.rows.filter(r=>+r.end_at>=dayStart),n=k=>(today.rows.find(r=>r.kind===k)||{n:0}).n;
 return {
  focus:s.title,secs:s.secs,startAt:+s.start_at,endAt:+s.end_at,
  during:{tasks:during.rows.filter(r=>r.kind==='task'||r.kind==='reminder').map(r=>({text:r.text,kind:r.kind,diff:r.detail&&r.detail.diff||0})),habits:during.rows.filter(r=>r.kind==='habit').map(r=>({text:r.text}))},
  today:{focusSecs:tdy.reduce((a,r)=>a+r.secs,0),sessions:tdy.length,tasks:n('task')+n('reminder'),habits:n('habit')},
  totals:{sessions:all.rows.length,focusSecs:all.rows.reduce((a,r)=>a+r.secs,0)},
  streak
 };
}

/* ---------- API ---------- */
async function api(req,res,url){
 const m=req.method,p=url.pathname;
 if(m!=='GET'&&m!=='HEAD'&&req.headers['x-requested-with']!=='smc')return fail(res,403,'Bad request.');
 if(p==='/api/signup'&&m==='POST'){
  const b=await jbody(req),u=str(b.username,40).trim().toLowerCase(),pw=str(b.password,200);
  if(!/^[a-z0-9_]{3,20}$/.test(u))return fail(res,400,'Usernames are 3 to 20 letters, numbers or underscores.');
  if(pw.length<8)return fail(res,400,'Passwords need at least 8 characters.');
  const k='s'+ip(req);if(limited(k))return fail(res,429,'Too many tries. Wait a few minutes.');
  miss(k);
  const h=await hashPw(pw);
  try{const r=await pool.query('INSERT INTO users(username,pass) VALUES($1,$2) RETURNING id',[u,h]);
   return send(res,200,{username:u},{'Set-Cookie':await startSession(res,r.rows[0].id)})}
  catch(e){if(e.code==='23505')return fail(res,409,'That username is taken.');throw e}
 }
 if(p==='/api/login'&&m==='POST'){
  const b=await jbody(req),u=str(b.username,40).trim().toLowerCase(),pw=str(b.password,200),k='l'+ip(req)+':'+u;
  if(limited(k))return fail(res,429,'Too many tries. Wait a few minutes.');
  const r=await pool.query('SELECT id,pass FROM users WHERE username=$1',[u]);
  const ok=await checkPw(pw,r.rows[0]?r.rows[0].pass:DUMMY);
  if(!r.rows[0]||!ok){miss(k);return fail(res,401,'Wrong username or password.')}
  tries.delete(k);
  return send(res,200,{username:u},{'Set-Cookie':await startSession(res,r.rows[0].id)});
 }
 if(p==='/api/logout'&&m==='POST'){
  const t=cookies(req).sid;if(t)await pool.query('DELETE FROM auth_tokens WHERE hash=$1',[sha(t)]);
  return send(res,200,{ok:true},{'Set-Cookie':cookieFor('',0)});
 }
 const me=await who(req);
 if(!me)return fail(res,401,'Please sign in.');
 const uid=me.id;
 if(p==='/api/me')return send(res,200,{username:me.username});

 if(p==='/api/cal'){
  if(m==='GET'){const r=await pool.query('SELECT cal FROM users WHERE id=$1',[uid]);return send(res,200,{token:r.rows[0].cal||null})}
  if(m==='POST'){const t=crypto.randomBytes(24).toString('base64url'),r=await pool.query('UPDATE users SET cal=COALESCE(cal,$2) WHERE id=$1 RETURNING cal',[uid,t]);return send(res,200,{token:r.rows[0].cal})}
  if(m==='DELETE'){await pool.query('UPDATE users SET cal=NULL WHERE id=$1',[uid]);return send(res,200,{token:null})}
 }

 if(p==='/api/items'&&m==='GET'){const r=await pool.query('SELECT data FROM items WHERE user_id=$1',[uid]);return send(res,200,r.rows.map(x=>x.data))}
 let mt=p.match(/^\/api\/items\/([^/]+)$/);
 if(mt){
  const id=mt[1];if(!ID.test(id))return fail(res,400,'Bad id.');
  if(m==='PUT'){const b=await jbody(req,16*1024);b.id=id;await pool.query('INSERT INTO items(user_id,id,data) VALUES($1,$2,$3) ON CONFLICT(user_id,id) DO UPDATE SET data=$3,updated=now()',[uid,id,JSON.stringify(b)]);return send(res,200,{ok:true})}
  if(m==='DELETE'){await pool.query('DELETE FROM items WHERE user_id=$1 AND id=$2',[uid,id]);return send(res,200,{ok:true})}
 }

 if(p==='/api/history'&&m==='POST'){
  const b=await jbody(req,8*1024),kind=str(b.kind,12),text=str(b.text,200).trim();
  if(!['task','habit','reminder'].includes(kind)||!text)return fail(res,400,'Bad entry.');
  const d={};if(b.detail&&typeof b.detail==='object'){if(+b.detail.diff)d.diff=num(b.detail.diff,1,3);if(b.detail.every)d.every=num(b.detail.every,1,365);if(b.detail.label)d.label=str(b.detail.label,20)}
  await pool.query('INSERT INTO history(user_id,kind,text,ref,detail) VALUES($1,$2,$3,$4,$5)',[uid,kind,text,str(b.ref,40)||null,JSON.stringify(d)]);
  return send(res,200,{ok:true});
 }
 if(p==='/api/history/undo'&&m==='POST'){
  const b=await jbody(req,2*1024),ref=str(b.ref,40);if(!ref)return fail(res,400,'Bad ref.');
  await pool.query("DELETE FROM history WHERE id=(SELECT id FROM history WHERE user_id=$1 AND ref=$2 AND kind='habit' AND at>now()-interval '2 days' ORDER BY at DESC LIMIT 1)",[uid,ref]);
  return send(res,200,{ok:true});
 }
 if(p==='/api/history'&&m==='GET'){
  const lim=num(url.searchParams.get('limit')||200,1,500),r=await pool.query('SELECT id,kind,text,detail,extract(epoch from at)*1000 AS at FROM history WHERE user_id=$1 ORDER BY at DESC LIMIT $2',[uid,lim]);
  return send(res,200,r.rows.map(x=>({id:+x.id,kind:x.kind,text:x.text,detail:x.detail||{},at:Math.round(+x.at)})));
 }

 if(p==='/api/sessions'&&m==='POST'){
  const b=await jbody(req,128*1024),id=str(b.id,40);if(!ID.test(id))return fail(res,400,'Bad id.');
  const s={title:str(b.title,60).trim()||'Untitled session',secs:num(b.secs,1,3*3600+60),dur:num(b.dur,1,30),start_at:num(b.startAt,0,9e15),end_at:num(b.endAt,0,9e15)};
  const thumb=/^data:image\/jpeg;base64,[A-Za-z0-9+/=]{1,80000}$/.test(b.thumb||'')?b.thumb:null;
  await pool.query('INSERT INTO sessions(user_id,id,title,secs,dur,start_at,end_at,thumb) VALUES($1,$2,$3,$4,$5,$6,$7,$8) ON CONFLICT(user_id,id) DO NOTHING',[uid,id,s.title,s.secs,s.dur,s.start_at,s.end_at,thumb]);
  const summary=await summarize(uid,s,num(b.dayStart,0,9e15),Math.round(+b.tz||0));
  await pool.query('UPDATE sessions SET summary=$3 WHERE user_id=$1 AND id=$2',[uid,id,JSON.stringify(summary)]);
  return send(res,200,{summary});
 }
 if(p==='/api/sessions'&&m==='GET'){
  const lim=url.searchParams.get('limit')?num(url.searchParams.get('limit'),1,200):null;
  const r=await pool.query('SELECT id,title,secs,dur,start_at,end_at,song,thumb,summary,(video IS NOT NULL) AS has FROM sessions WHERE user_id=$1 ORDER BY end_at DESC'+(lim?' LIMIT '+lim:''),[uid]);
  return send(res,200,r.rows.map(x=>({id:x.id,title:x.title,secs:x.secs,dur:x.dur,startAt:+x.start_at,endAt:+x.end_at,song:x.song,thumb:x.thumb,summary:x.summary,hasVideo:x.has})));
 }
 mt=p.match(/^\/api\/sessions\/([^/]+)(\/video)?$/);
 if(mt){
  const id=mt[1];if(!ID.test(id))return fail(res,400,'Bad id.');
  if(mt[2]){
   if(m==='PUT'){
    const mime=String(req.headers['content-type']||'').split(';')[0];if(!/^video\/(webm|mp4)$/.test(mime))return fail(res,415,'Unsupported video type.');
    const buf=await body(req,40*1024*1024);if(!buf.length)return fail(res,400,'Empty video.');
    const r=await pool.query('UPDATE sessions SET video=$3,mime=$4 WHERE user_id=$1 AND id=$2',[uid,id,buf,mime]);
    return r.rowCount?send(res,200,{ok:true}):fail(res,404,'No such session.');
   }
   if(m==='GET'||m==='HEAD'){
    const r=await pool.query('SELECT video,mime FROM sessions WHERE user_id=$1 AND id=$2',[uid,id]);
    if(!r.rows[0]||!r.rows[0].video)return fail(res,404,'No video.');
    const v=r.rows[0].video,size=v.length,h={'Content-Type':r.rows[0].mime||'video/webm','Accept-Ranges':'bytes','Cache-Control':'private, max-age=3600','X-Content-Type-Options':'nosniff'};
    const rg=/^bytes=(\d*)-(\d*)$/.exec(req.headers.range||'');
    if(rg){let a=rg[1]===''?size-(+rg[2]||0):+rg[1],z=rg[1]===''||rg[2]===''?size-1:Math.min(+rg[2],size-1);
     if(!(a>=0&&a<=z&&a<size)){res.writeHead(416,{'Content-Range':'bytes */'+size});return res.end()}
     res.writeHead(206,{...h,'Content-Range':`bytes ${a}-${z}/${size}`,'Content-Length':z-a+1});return res.end(m==='HEAD'?undefined:v.subarray(a,z+1))}
    res.writeHead(200,{...h,'Content-Length':size});return res.end(m==='HEAD'?undefined:v);
   }
  }else{
   if(m==='PATCH'){const b=await jbody(req,4*1024);await pool.query('UPDATE sessions SET song=$3 WHERE user_id=$1 AND id=$2',[uid,id,JSON.stringify(cleanSong(b.song))]);return send(res,200,{ok:true})}
   if(m==='DELETE'){await pool.query('DELETE FROM sessions WHERE user_id=$1 AND id=$2',[uid,id]);return send(res,200,{ok:true})}
  }
 }
 return fail(res,404,'Not found.');
}

/* ---------- static pages ---------- */
const PAGES={'/':'index.html','/index.html':'index.html','/login.html':'login.html','/thumb.png':'thumb.png'};
const TYPES={'.html':'text/html; charset=utf-8','.png':'image/png'};
const SEC={'X-Content-Type-Options':'nosniff','X-Frame-Options':'DENY','Referrer-Policy':'same-origin','Permissions-Policy':'camera=(self), microphone=()'};
const server=http.createServer(async(req,res)=>{
 try{
  const url=new URL(req.url,'http://x');
  for(const k in SEC)res.setHeader(k,SEC[k]);
  if(url.pathname==='/healthz'){res.writeHead(200);return res.end('ok')}
  if(url.pathname.startsWith('/api/'))return await api(req,res,url);
  const feed=/^\/cal\/([A-Za-z0-9_-]{32})\.ics$/.exec(url.pathname);if(feed&&(req.method==='GET'||req.method==='HEAD'))return await calendarFeed(res,feed[1]);
  const f=PAGES[url.pathname];
  if(!f||(req.method!=='GET'&&req.method!=='HEAD')){res.writeHead(404,{'Content-Type':'text/plain'});return res.end('Not found')}
  const data=fs.readFileSync(path.join(__dirname,f));
  res.writeHead(200,{'Content-Type':TYPES[path.extname(f)],'Cache-Control':'no-cache','Content-Length':data.length});res.end(req.method==='HEAD'?undefined:data);
 }catch(e){
  if(!res.headersSent){fail(res,e.code===413?413:e.code===400?400:500,e.code===413?'That is too large.':e.code===400?'Bad request.':'Something went wrong.')}
  if(!e.code||typeof e.code!=='number')console.error(e);
 }
});
pool.query(SCHEMA).then(()=>server.listen(PORT,()=>console.log('listening',PORT))).catch(e=>{console.error('schema failed',e);process.exit(1)});
