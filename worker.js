/* Parses the book data off the main thread and hands back compact typed arrays.
   The site follows the live data in momtale-v3, so a new narration needs no rebuild here. */
'use strict';

function jsonAfter(text){
  if(!text) return null;
  const a=text.search(/[\[{]/);
  if(a<0) return null;
  let b=Math.max(text.lastIndexOf(']'), text.lastIndexOf('}'));
  if(b<=a) return null;
  try{ return JSON.parse(text.slice(a,b+1)); }catch(e){ return null; }
}

function buildPart(p){
  const u=p.u||[];
  const count=u.length;
  const text=new Array(count), a=new Float64Array(count), b=new Float64Array(count), page=new Int32Array(count);
  const ws=new Int32Array(count), wc=new Int32Array(count);
  const kind=new Uint8Array(count);
  let totalWords=0;
  for(let i=0;i<count;i++){
    const s=u[i];
    const words=String(s[0]||'').split(/\s+/).filter(Boolean);
    text[i]=words.join(' ');
    a[i]=+s[1]||0; b[i]=+s[2]||0; page[i]=+s[3]||0; kind[i]=+s[5]||0;
    ws[i]=totalWords; wc[i]=words.length; totalWords+=words.length;
  }
  const wt0=new Float64Array(totalWords), wt1=new Float64Array(totalWords);
  for(let i=0;i<count;i++){
    const s=u[i];
    const words=text[i]?text[i].split(' '):[];
    const src=s[4];
    const base=ws[i];
    if(src && src.length===words.length){
      for(let k=0;k<words.length;k++){ wt0[base+k]=+src[k][1]; wt1[base+k]=+src[k][2]; }
    }else{
      const A=a[i], B=b[i];
      let tot=0; const lens=words.map(w=>w.length+1);
      lens.forEach(l=>{tot+=l;});
      let acc=0;
      for(let k=0;k<words.length;k++){
        const t0=A+(B-A)*acc/(tot||1); acc+=lens[k];
        const t1=A+(B-A)*acc/(tot||1);
        wt0[base+k]=t0; wt1[base+k]=t1;
      }
    }
  }
  return {dur:+p.dur||0, count, text, a, b, page, ws, wc, wt0, wt1, totalWords, kind};
}

/* the parsed book is kept locally, keyed by the data hash, so a repeat visit reads no book data at all */
function idb(){
  return new Promise((res,rej)=>{
    let r;
    try{ r=indexedDB.open('mbf-data',1); }catch(err){ rej(err); return; }
    r.onupgradeneeded=()=>{ try{ r.result.createObjectStore('data'); }catch(err){} };
    r.onsuccess=()=>res(r.result);
    r.onerror=()=>rej(r.error);
  });
}
function idbGet(k){
  return idb().then(db=>new Promise(res=>{
    try{
      const q=db.transaction('data','readonly').objectStore('data').get(k);
      q.onsuccess=()=>res(q.result||null); q.onerror=()=>res(null);
    }catch(e){ res(null); }
  })).catch(()=>null);
}
function idbPut(k,v){
  return idb().then(db=>new Promise(res=>{
    try{
      const tx=db.transaction('data','readwrite'); tx.objectStore('data').put(v,k);
      tx.oncomplete=()=>res(true); tx.onerror=()=>res(false);
    }catch(e){ res(false); }
  })).catch(()=>false);
}

self.onmessage=async function(e){
  const base=e.data.base, dataBase=(e.data.data!==undefined?e.data.data:base), q=e.data.q;
  try{
    let ver='';
    try{ const vr=await fetch(dataBase+'data/ver.js',{cache:'no-cache'}); if(vr.ok) ver=(await vr.text()).trim().replace(/\s+/g,''); }catch(err){}
    const key='b:'+q+':'+ver;
    const hit=await idbGet(key);
    if(hit && hit.parts && hit.parts.length){
      const transfer=[];
      hit.parts.forEach(p=>{ transfer.push(p.a.buffer,p.b.buffer,p.page.buffer,p.ws.buffer,p.wc.buffer,p.wt0.buffer,p.wt1.buffer); if(p.kind) transfer.push(p.kind.buffer); });
      hit.ok=true; hit.cached=true; hit.sizes={book:0,toc:0};
      self.postMessage(hit, transfer);
      return;
    }
    const sizes={};
    const grab=(name,url)=>fetch(url).then(r=>{
      if(!r.ok) throw new Error(name+' '+r.status);
      sizes[name]=+r.headers.get('content-length')||0;
      return r.text();
    });
    const [bt, tt]=await Promise.all([
      grab('book', dataBase+'data/book.js?v='+q),
      grab('toc', dataBase+'data/toc.js?v='+q)
    ]);
    const B=jsonAfter(bt), T=jsonAfter(tt);
    if(!B||!B.parts) throw new Error('book.js is not in the expected shape');
    const parts=(B.parts||[]).map(buildPart);
    const transfer=[];
    parts.forEach(p=>{ transfer.push(p.a.buffer,p.b.buffer,p.page.buffer,p.ws.buffer,p.wc.buffer,p.wt0.buffer,p.wt1.buffer); if(p.kind) transfer.push(p.kind.buffer); });
    const payload={
      ok:true,
      title:B.title||'', sub:B.sub||'', author:B.author||'',
      toc:Array.isArray(T)?T:[],
      sizes, cached:false,
      parts
    };
    try{ await idbPut(key,payload); }catch(err){}
    self.postMessage(payload, transfer);
  }catch(err){
    self.postMessage({ok:false, error:String(err&&err.message||err)});
  }
};
