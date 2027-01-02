/* ممتلئ بالفراغ — reader v5
   Same book, same paper. The heavy parts (data + audio) stay in momtale-v3 and are read from there,
   so a new narration lands here with no rebuild: segments.js is fetched first and its hash keys the data. */
(function(){
'use strict';

/* ------------------------------------------------------------------ config */
const BASE = 'https://momtale-reader.github.io/momtale-v3/';
const V = '4';
/* Bump AUDIO_V whenever the audio in momtale-v3 changes. It goes on every audio URL, so a new
   value makes every browser fetch fresh bytes by itself - no button, no waiting for a cache to expire. */
const AUDIO_V = 'a1f9c4d';
const PERF = /[?&]perf=1/.test(location.search);
const T0 = performance.now();
function log(){ if(PERF) console.log.apply(console, ['[perf]'].concat([].slice.call(arguments))); }

/* ------------------------------------------------------------------ helpers */
const AR='٠١٢٣٤٥٦٧٨٩';
const ar=n=>String(n).replace(/[0-9]/g,d=>AR[+d]);
function fmt(s){
  s=Math.max(0,Math.floor(s||0));
  const h=Math.floor(s/3600), m=Math.floor((s%3600)/60), x=s%60;
  return (h?ar(h)+':':'')+ar(String(m).padStart(2,'0'))+':'+ar(String(x).padStart(2,'0'));
}
function jsonAfter(text){
  if(!text) return null;
  const a=text.search(/[\[{]/); if(a<0) return null;
  const b=Math.max(text.lastIndexOf(']'),text.lastIndexOf('}'));
  if(b<=a) return null;
  try{ return JSON.parse(text.slice(a,b+1)); }catch(e){ return null; }
}
function hash(s){
  let h=2166136261>>>0;
  for(let i=0;i<s.length;i++){ h^=s.charCodeAt(i); h=Math.imul(h,16777619)>>>0; }
  return h.toString(36);
}
function absUrl(u){ try{ return new URL(u, BASE).href; }catch(e){ return u; } }
function withAudioV(u){
  if(!u) return u;
  return u + (u.indexOf('?')>=0?'&':'?') + 'v=' + encodeURIComponent(AUDIO_V);
}
const $ = id => document.getElementById(id);

/* ------------------------------------------------------------------ elements */
const flow=$('flow'), reader=$('reader'), pageNum=$('pageNum'), pageInfo=pageNum.parentNode,
      fill=$('fill'), bufEl=$('buf'), knob=$('knob'), track=$('track'), tip=$('tip'),
      tcur=$('tcur'), ttot=$('ttot'), playBtn=$('play'), speedBtn=$('speedBtn'), speedLbl=$('speedLbl'),
      speedMenu=$('speedMenu'), jumpBtn=$('jump'), resumeBox=$('resume'), resumeTxt=$('resumeTxt'),
      resumeGo=$('resumeGo'), resumeStart=$('resumeFromStart'), panel=$('panel'), scrim=$('scrim'),
      nowBox=$('nowBox'), bmList=$('bmList'), tocList=$('tocList'), tocSearch=$('tocSearch'),
      chapbar=$('chapbar'), cb1=$('cb1'), cb2=$('cb2'), quickRow=$('quickRow'), verLine=$('verLine'),
      fsDots=$('fsDots'), timeBox=$('timeBox');

/* ------------------------------------------------------------------ state */
let SEG=[], starts=[], TOTAL=0;
let parts=[], SENT=[], WT0=null, WT1=null, TOCG=[], partOff=[];
let curSent=-1, curWord=-1, lastSentEl=null, lastWordEl=null, lastPage=null;
let started=false, playing=false, ready=false, failed=false;
let userScrolledAt=0, autoScrollAt=0, rafId=0;
let winFrom=0, winTo=0, winRaf=0;
const hydrated=new Set();
let chap1=null, chap2=null, lastChapH=-1;
let timeMode='total';

/* ------------------------------------------------------------------ storage */
const K_POS='mbf.v5.pos', K_BM='mbf.v5.bm', K_FS='mbf.v5.fs', K_AMB='mbf.v5.amb';
function lsGet(k){ try{ return JSON.parse(localStorage.getItem(k)||'null'); }catch(e){ return null; } }
function lsSet(k,v){ try{ localStorage.setItem(k, JSON.stringify(v)); }catch(e){} }
let saveTimer=0;
function save(){
  if(!ready) return;
  lsSet(K_POS,{t:Math.round(gt()*10)/10, rate:audioRate(), ts:Date.now()});
}
function saveThrottled(){ const now=Date.now(); if(now-saveTimer>4000){ saveTimer=now; save(); } }
function restorePos(){
  let st=lsGet(K_POS);
  if(!st){ st=lsGet('mbf.reader.v3'); }        /* carry his place over from the old site */
  return st;
}

/* ------------------------------------------------------------------ audio (two elements, gapless handoff) */
const elA=new Audio(), elB=new Audio();
elA.preload='metadata'; elB.preload='metadata';
let act=elA, idle=elB, curSeg=-1, handoffAt=0;
let pendingT=null, pendingAt=0;
function audioRate(){ return act.playbackRate||1; }

function segIndexFor(t){
  let lo=0, hi=starts.length-1, ans=0;
  while(lo<=hi){ const m=(lo+hi)>>1; if(starts[m]<=t){ ans=m; lo=m+1; } else hi=m-1; }
  return ans;
}
function rawT(){ return curSeg<0?0:(SEG[curSeg][0]+(act.currentTime||0)); }
function gt(){
  const raw=rawT();
  if(pendingT!==null){
    if(Math.abs(raw-pendingT)<=2){ pendingT=null; return raw; }
    if(Date.now()-pendingAt>8000){ pendingT=null; return raw; }
    return pendingT;
  }
  return raw;
}
function setSeg(el,i){ el.dataset.seg=String(i); el.src=SEG[i][2]; el.load(); }
function loadFirst(i){
  curSeg=i; setSeg(act,i);
}
function playAt(t, play){
  if(!SEG.length) return;
  t=Math.max(0, Math.min(TOTAL-0.4, t));
  const i=segIndexFor(t), local=Math.max(0, t-SEG[i][0]);
  pendingT=t; pendingAt=Date.now(); window.__lastSeek=t; advancing=false;
  if(i!==curSeg){ curSeg=i; setSeg(act,i); }
  const apply=()=>{
    try{ act.currentTime=local; }catch(e){}
    if(play){ started=true; act.play().catch(()=>{}); }
    render(true);
  };
  if(act.readyState>=1) apply();
  else act.addEventListener('loadedmetadata', apply, {once:true});
  curSent=-1; curWord=-1; render(true);
  /* a seek moves the view: the sentence you asked for should be on screen */
  if(!dragging){
    const si=sentIndexFor(t);
    const rec=SENT[si];
    if(rec){
      userScrolledAt=0;
      if(si===0) reader.scrollTo({top:0,behavior:'instant'});
      else scrollToEl(rec.el);
      if(!winRaf) winRaf=requestAnimationFrame(()=>{ winRaf=0; updateWindow(true); });
    }
  }
  save();
}
let advancing=false;
function prefetchNext(){
  if(advancing || curSeg<0 || curSeg>=SEG.length-1) return;
  const left=SEG[curSeg][1]-rawT();
  if(left<25 && idle.dataset.seg!==String(curSeg+1)) setSeg(idle, curSeg+1);
}
function beginAdvance(){
  if(advancing || curSeg<0 || curSeg>=SEG.length-1) return;
  const next=curSeg+1;
  advancing=true;
  if(idle.dataset.seg!==String(next)) setSeg(idle,next);
  const go=()=>{
    if(!advancing) return;
    advancing=false;
    if(idle.dataset.seg!==String(next)) return;
    try{ idle.currentTime=0; }catch(e){}
    idle.playbackRate=act.playbackRate;
    handoffAt=Date.now();
    idle.play().catch(()=>{});
    try{ act.pause(); }catch(e){}
    const tmp=act; act=idle; idle=tmp;
    curSeg=next; pendingT=null;
    try{ idle.removeAttribute('src'); idle.dataset.seg=''; idle.load(); }catch(e){}
    render(true);
  };
  if(idle.readyState>=2) go();
  else idle.addEventListener('canplay',go,{once:true});
}
function togglePlay(){
  if(!SEG.length) return;
  if(act.paused){
    started=true;
    if(curSeg<0) loadFirst(0);
    act.play().catch(()=>{});
  } else act.pause();
}
[elA,elB].forEach(el=>{
  el.addEventListener('play',()=>{ if(el!==act) return; playing=true; started=true;
    playBtn.classList.add('playing'); playBtn.setAttribute('aria-label','إيقاف مؤقت'); hideResume(); startLoop(); });
  el.addEventListener('playing',()=>{ if(el!==act) return; setBuffering(false); });
  el.addEventListener('pause',()=>{ if(el!==act) return;
    if(Date.now()-handoffAt<500) return;
    playing=false; playBtn.classList.remove('playing'); playBtn.setAttribute('aria-label','تشغيل');
    cancelAnimationFrame(rafId); render(true); save(); updateJump(); });
  el.addEventListener('timeupdate',()=>{ if(el!==act) return;
    const left=SEG[curSeg]?SEG[curSeg][1]-rawT():99;
    if(left<0.35 && !act.paused) beginAdvance(); else prefetchNext();
    if(!playing) render(true); saveThrottled(); });
  el.addEventListener('waiting',()=>{ if(el!==act) return; setBuffering(true); });
  el.addEventListener('canplay',()=>{ if(el!==act) return; setBuffering(false); });
  el.addEventListener('ended',()=>{ if(el!==act) return; beginAdvance(); });
  el.addEventListener('seeked',()=>{ if(el!==act) return; if(!playing) render(true); });
  el.addEventListener('loadedmetadata',()=>{ if(el!==act) return; if(!playing) render(true); });
  el.addEventListener('error',()=>{});
});
function setBuffering(on){ playBtn.classList.toggle('buffering',!!on); }

/* ------------------------------------------------------------------ timeline map */
function partOffsets(parts, seg){
  const off=[]; let acc=0;
  for(let i=0;i<parts.length;i++){
    let snap=null;
    if(seg.length){
      for(let j=0;j<seg.length;j++){
        if(Math.abs(seg[j][0]-acc)<1.5 && (i===0 || seg[j][0]>off[i-1]+60)){ snap=seg[j][0]; break; }
      }
    }
    off.push(snap!==null?snap:acc);
    acc+=parts[i].dur;
  }
  return off;
}
function partIndexFor(t){
  let lo=0, hi=partOff.length-1, ans=0;
  while(lo<=hi){ const m=(lo+hi)>>1; if(partOff[m]<=t){ ans=m; lo=m+1; } else hi=m-1; }
  return ans;
}
function sentIndexFor(t){
  if(!SENT.length) return -1;
  let lo=0, hi=SENT.length-1, ans=0;
  while(lo<=hi){ const m=(lo+hi)>>1; if(SENT[m].a<=t){ ans=m; lo=m+1; } else hi=m-1; }
  return ans;
}
function wordIndexFor(t){
  if(!WT0 || !WT0.length) return -1;
  let lo=0, hi=WT0.length-1, ans=-1;
  while(lo<=hi){ const m=(lo+hi)>>1; if(WT0[m]<=t){ ans=m; lo=m+1; } else hi=m-1; }
  return ans;
}
function sentForWord(wi){
  if(wi<0 || !SENT.length) return -1;
  let lo=0, hi=SENT.length-1, ans=0;
  while(lo<=hi){ const m=(lo+hi)>>1; if(SENT[m].ws<=wi){ ans=m; lo=m+1; } else hi=m-1; }
  return ans;
}
function tocIndexFor(t){
  if(!TOCG.length) return -1;
  let lo=0, hi=TOCG.length-1, ans=-1;
  while(lo<=hi){ const m=(lo+hi)>>1; if(TOCG[m].g<=t){ ans=m; lo=m+1; } else hi=m-1; }
  return ans;
}

/* ------------------------------------------------------------------ build the text */
const HEAD_NAMES=['الأول','الثاني','الثالث','الرابع','الخامس','السادس','السابع','الثامن'];
function assemble(payload){
  parts=payload.parts||[];
  partOff=partOffsets(parts, SEG);
  if(!TOTAL && SEG.length) TOTAL=SEG[SEG.length-1][1];
  if(!TOTAL) TOTAL=parts.reduce((a,p)=>a+p.dur,0);
  let nWords=0, nSents=0;
  parts.forEach(p=>{ nWords+=p.totalWords; nSents+=p.count; });
  WT0=new Float64Array(nWords); WT1=new Float64Array(nWords);
  SENT=new Array(nSents);
  let wi=0, si=0;
  for(let pi=0; pi<parts.length; pi++){
    const p=parts[pi], o=partOff[pi];
    for(let k=0;k<p.count;k++){
      const start=wi, cnt=p.wc[k], base=p.ws[k];
      for(let j=0;j<cnt;j++){ WT0[wi]=p.wt0[base+j]+o; WT1[wi]=p.wt1[base+j]+o; wi++; }
      SENT[si]={idx:si, p:pi, text:p.text[k], a:p.a[k]+o, b:p.b[k]+o, page:p.page[k], ws:start, wc:cnt, kind:(p.kind?p.kind[k]:0), el:null, wel:null};
      si++;
    }
  }
  TOCG=(payload.toc||[]).map(e=>{
    const o=partOff[(e.p||1)-1];
    const g=(o!==undefined?o:(SEG[(e.p||1)-1]?SEG[(e.p||1)-1][0]:0))+(+e.s||0);
    return {t:e.t, l:e.l, p:e.p, g};
  }).sort((x,y)=>x.g-y.g);
  return payload;
}

function buildText(meta){
  flow.innerHTML='';
  const frag=document.createDocumentFragment();
  const tp=document.createElement('div');
  tp.className='titlepage';
  tp.innerHTML='<h1></h1><p class="sub"></p><p class="au"></p><p class="orn">❖</p>';
  tp.querySelector('h1').textContent=meta.title;
  tp.querySelector('.sub').textContent=meta.sub;
  tp.querySelector('.au').textContent=meta.author;
  frag.appendChild(tp);

  for(let pi=0; pi<parts.length; pi++){
    const sec=document.createElement('section');
    sec.className='part'; sec.dataset.part=pi+1;
    if(pi>0){
      const h=document.createElement('div'); h.className='parthead';
      h.textContent='الجزء '+(HEAD_NAMES[pi]||ar(pi+1));
      sec.appendChild(h);
    }
    const p=parts[pi];
    let shownPage=null;
    for(let k=0;k<p.count;k++){
      const s=p.sentsRef[k];
      if(s.page && s.page!==shownPage){
        const pn=document.createElement('span'); pn.className='pnum'; pn.textContent=ar(s.page);
        sec.appendChild(pn); shownPage=s.page;
      }
      const span=document.createElement('span');
      span.className='u'+(s.kind===1?' h':s.kind===2?' line':''); span.dataset.i=s.idx; span.textContent=s.text+' ';
      sec.appendChild(span); s.el=span;
    }
    frag.appendChild(sec);
  }
  flow.appendChild(frag);

  /* chapter headings sit in the flow, at the sentence where they start.
     When the heading is already its own line in the text (kind 1), that line is the heading:
     give it the level's style instead of adding a second copy of the same words. */
  const nm=t=>String(t).replace(/[•:،.؛\s]/g,'');
  const headByText=new Map();
  SENT.forEach(s=>{ if(s.kind===1) headByText.set(nm(s.text), s); });
  TOCG.forEach(e=>{
    if(e.l>2) return;
    const hs=headByText.get(nm(e.t));
    if(hs && hs.el){
      hs.kind = e.l===1 ? 3 : 1;
      hs.el.className = 'u ' + (e.l===1 ? 'h1' : 'h');
      return;
    }
    const i=sentIndexFor(e.g+0.02);
    const tgt=SENT[i]?SENT[i].el:null;
    if(!tgt || !tgt.parentNode) return;
    const hd=document.createElement('div');
    hd.className='chaphead l'+e.l; hd.textContent=e.t;
    tgt.parentNode.insertBefore(hd,tgt);
    e.hd=hd;
  });
  ttot.textContent=fmt(TOTAL);
}

/* ------------------------------------------------------------------ word spans on demand */
function hydrate(i){
  const s=SENT[i];
  if(!s || s.wel || !s.text) return;
  const words=s.text.split(' ');
  const frag=document.createDocumentFragment();
  const wel=new Array(words.length);
  for(let k=0;k<words.length;k++){
    const w=document.createElement('span');
    w.className='w'; w.textContent=words[k]; w.dataset.w=s.ws+k;
    frag.appendChild(w); frag.appendChild(document.createTextNode(' '));
    wel[k]=w;
  }
  s.el.textContent='';
  s.el.appendChild(frag);
  s.wel=wel; hydrated.add(i);
  if(i===curSent) markWord();
}
function dehydrate(i){
  const s=SENT[i];
  if(!s || !s.wel || i===curSent) return;
  s.el.textContent=s.text+' ';
  s.wel=null; hydrated.delete(i);
}
function hydrateRange(from,to){
  from=Math.max(0,from); to=Math.min(SENT.length-1,to);
  for(let i=from;i<=to;i++) hydrate(i);
  const keepFrom=from-45, keepTo=to+45;
  hydrated.forEach(i=>{ if(i<keepFrom || i>keepTo) dehydrate(i); });
  winFrom=from; winTo=to;
}
function updateWindow(force){
  if(!SENT.length) return;
  const rr=reader.getBoundingClientRect();
  const xs=[rr.left+rr.width*0.5, rr.left+rr.width*0.28, rr.left+rr.width*0.72];
  const ys=[rr.top+10, rr.top+rr.height*0.3, rr.top+rr.height*0.6, rr.bottom-12];
  let lo=Infinity, hi=-1;
  for(let a=0;a<ys.length;a++){
    for(let b=0;b<xs.length;b++){
      const el=document.elementFromPoint(xs[b], ys[a]);
      const u=el && el.closest ? el.closest('.u') : null;
      if(u && u.dataset.i){ const i=+u.dataset.i; if(i<lo) lo=i; if(i>hi) hi=i; }
    }
    if(hi>=0 && a>=1) break;
  }
  if(hi<0){ if(force) hydrateRange(Math.max(0,curSent-4), Math.max(0,curSent+4)); return; }
  if(!force && lo>=winFrom+3 && hi<=winTo-3) return;
  hydrateRange(lo-12, hi+12);
}
function markWord(){
  if(curSent<0 || !SENT[curSent]) return;
  const s=SENT[curSent];
  if(!s.wel) return;
  const k=curWord-s.ws;
  if(k<0 || k>=s.wel.length) return;
  if(lastWordEl) lastWordEl.classList.remove('cur');
  lastWordEl=s.wel[k];
  lastWordEl.classList.add('cur');
}

/* ------------------------------------------------------------------ render */
function paintProgress(t){
  if(!TOTAL) return;
  const pct=TOTAL?Math.min(100,Math.max(0,t/TOTAL*100)):0;
  fill.style.width=pct.toFixed(3)+'%';
  if(knob) knob.style.insetInlineStart='calc('+pct.toFixed(3)+'% - '+(pct/100*11).toFixed(2)+'px)';
  let bufEnd=0;
  try{ if(curSeg>=0 && act.buffered.length) bufEnd=SEG[curSeg][0]+act.buffered.end(act.buffered.length-1); }catch(e){}
  if(bufEnd>t) bufEl.style.width=Math.min(100,bufEnd/TOTAL*100).toFixed(3)+'%';
  if(timeMode==='remaining'){ tcur.textContent='−'+fmt(Math.max(0,TOTAL-t)); ttot.textContent=fmt(TOTAL); }
  else { tcur.textContent=fmt(t); }
}
function scrollToEl(el, off){
  if(!el) return;
  const rr=reader.getBoundingClientRect(), er=el.getBoundingClientRect();
  if(off===undefined){
    const cb=chapbar.getBoundingClientRect().bottom-rr.top;
    off=(cb>0?cb:0)+10;
  }
  const top=Math.max(0, reader.scrollTop+(er.top-rr.top)-off);
  autoScrollAt=Date.now()+1400;
  reader.scrollTo({top:top,behavior:'instant'});
}
function ensureVisible(el){
  if(Date.now()-userScrolledAt<7000) return;
  const rr=reader.getBoundingClientRect(), er=el.getBoundingClientRect();
  const band=rr.height*0.26, offTop=er.top-rr.top;
  if(offTop<band || er.bottom>rr.bottom-band*0.7){
    autoScrollAt=Date.now()+1400;
    reader.scrollTo({top:Math.max(0, reader.scrollTop+offTop-rr.height*0.32),behavior:'smooth'});
  }
}
function updateChap(t){
  if(!TOCG.length){ chapbar.hidden=true; return; }
  if(chapbar.hidden) chapbar.hidden=false;
  const i=Math.max(0,tocIndexFor(t));
  let l1='', l2='';
  for(let k=i;k>=0;k--){ const e=TOCG[k]; if(e.l===1){ l1=e.t; break; } if(e.l===2 && !l2) l2=e.t; }
  if(!l1) l1=TOCG[0].t;
  if(l1!==chap1 || l2!==chap2){
    if(l1!==chap1){ chap1=l1; cb1.textContent=l1; }
    if(l2!==chap2){ chap2=l2; cb2.textContent=l2; }
    const hh=chapbar.offsetHeight;
    if(hh!==lastChapH){ lastChapH=hh; document.documentElement.style.setProperty('--chap-h',hh+'px'); }
  }
}
function updateJump(){
  if(panel && !panel.hidden){ nowBox.textContent='أنت الآن عند '+labelFor(gt()); }
  if(!started || curSent<0 || !SENT[curSent]){ jumpBtn.classList.remove('show'); return; }
  const rr=reader.getBoundingClientRect(), er=SENT[curSent].el.getBoundingClientRect();
  jumpBtn.classList.toggle('show', er.bottom<rr.top+10 || er.top>rr.bottom-10);
}
function render(force){
  if(!ready) return;
  const t=gt();
  paintProgress(t); updateChap(t);
  const si=sentIndexFor(t);
  if(si!==curSent){
    if(lastSentEl) lastSentEl.classList.remove('cur');
    curSent=si;
    const rec=SENT[si];
    if(rec){
      if(!rec.wel) hydrate(si);
      rec.el.classList.add('cur'); lastSentEl=rec.el;
      if(started) ensureVisible(rec.el);
      if(rec.page && rec.page!==lastPage){
        lastPage=rec.page; pageNum.textContent=ar(rec.page);
        pageInfo.classList.add('flip');
        setTimeout(()=>pageInfo.classList.remove('flip'),260);
      }
    }
  }
  const wi=wordIndexFor(t);
  if(wi!==curWord || force){
    curWord=wi;
    if(wi>=0){
      const sw=sentForWord(wi);
      if(sw>=0 && sw!==curSent && !SENT[sw].wel) hydrate(sw);
      markWord();
    } else if(lastWordEl){ lastWordEl.classList.remove('cur'); lastWordEl=null; }
  }
  updateJump();
  if(panel && !panel.hidden) markTocRow();
}
function tick(){ if(!playing) return; render(); rafId=requestAnimationFrame(tick); }
function startLoop(){ cancelAnimationFrame(rafId); rafId=requestAnimationFrame(tick); }

/* ------------------------------------------------------------------ controls */
playBtn.addEventListener('click',togglePlay);
$('back15').addEventListener('click',()=>playAt(gt()-15, !act.paused));
$('fwd15').addEventListener('click',()=>playAt(gt()+15, !act.paused));
$('prev').addEventListener('click',()=>scrollByPage(-1));
$('next').addEventListener('click',()=>scrollByPage(1));
timeBox.addEventListener('click',()=>{ timeMode=timeMode==='total'?'remaining':'total'; render(true); });

function scrollByPage(dir){
  if(!SENT.length){ reader.scrollBy({top:dir*reader.clientHeight*0.9,behavior:'smooth'}); return; }
  const first=SENT[sentIndexFor(gt())];
  if(first){
    const rr=reader.getBoundingClientRect(), er=first.el.getBoundingClientRect();
    if((dir>0 && er.top>rr.bottom-40) || (dir<0 && er.bottom<rr.top+40)){
      userScrolledAt=Date.now();
      reader.scrollTo({top:Math.max(0,reader.scrollTop+(er.top-rr.top)-rr.height*0.3),behavior:'smooth'});
      return;
    }
  }
  userScrolledAt=Date.now();
  reader.scrollBy({top:dir*reader.clientHeight*0.9,behavior:'smooth'});
}

/* speed */
const RATES=[0.8,1,1.15,1.3,1.5,1.75,2];
function rateLabel(r){ return (r===1?'١':ar(String(r).replace('.','٫')))+'×'; }
function buildSpeedMenu(){
  speedMenu.innerHTML='';
  RATES.forEach(r=>{
    const b=document.createElement('button');
    b.type='button'; b.setAttribute('role','menuitemradio');
    b.textContent=rateLabel(r); b.dataset.rate=r;
    b.setAttribute('aria-checked',String(Math.abs(audioRate()-r)<0.001));
    b.addEventListener('click',()=>{
      elA.playbackRate=r; elB.playbackRate=r; speedLbl.textContent=rateLabel(r);
      buildSpeedMenu(); closeMenu(); save();
    });
    speedMenu.appendChild(b);
  });
}
function openMenu(){ speedMenu.hidden=false; buildSpeedMenu(); }
function closeMenu(){ speedMenu.hidden=true; }
speedBtn.addEventListener('click',e=>{ e.stopPropagation(); speedMenu.hidden?openMenu():closeMenu(); });
document.addEventListener('click',e=>{ if(!speedMenu.hidden && !speedMenu.contains(e.target) && e.target!==speedBtn) closeMenu(); });

/* click a word = play from it */
function wordAtChar(txt, off){
  let idx=0, inWord=false;
  for(let i=0;i<off && i<txt.length;i++){
    if(/\s/.test(txt[i])) inWord=false;
    else { if(!inWord){ idx++; inWord=true; } }
  }
  return Math.max(0, idx-1);
}
function wordFromPoint(x,y,s){
  let node=null, off=0;
  if(document.caretRangeFromPoint){
    const r=document.caretRangeFromPoint(x,y);
    if(r){ node=r.startContainer; off=r.startOffset; }
  } else if(document.caretPositionFromPoint){
    const p=document.caretPositionFromPoint(x,y);
    if(p){ node=p.offsetNode; off=p.offset; }
  }
  if(!node) return -1;
  if(node.nodeType===3){
    const pe=node.parentElement;
    const ws=pe && pe.closest ? pe.closest('.w') : null;
    if(ws && s.wel){ const k=s.wel.indexOf(ws); if(k>=0) return k; }
    if(pe===s.el) return wordAtChar(s.text, off);
    let prev=node.previousSibling;
    while(prev && !(prev.nodeType===1 && prev.classList && prev.classList.contains('w'))) prev=prev.previousSibling;
    if(prev && s.wel){ const k=s.wel.indexOf(prev); if(k>=0) return k; }
  }
  return -1;
}
flow.addEventListener('click',e=>{
  const u=e.target.closest ? e.target.closest('.u') : null;
  if(!u) return;
  const s=SENT[+u.dataset.i];
  if(!s) return;
  let k=-1;
  const w=e.target.closest ? e.target.closest('.w') : null;
  if(w && s.wel){ k=s.wel.indexOf(w); }
  if(k<0) k=wordFromPoint(e.clientX,e.clientY,s);
  if(k<0) k=0;
  if(k>=s.wc) k=s.wc-1;
  const wi=s.ws+k;
  /* start a whisker before the word so a click never opens mid-word, but never
     back over the pause that separates it from the word before */
  let t=WT0[wi];
  const prevEnd = wi>0 ? WT1[wi-1] : 0;
  t = Math.max(t-0.2, prevEnd+0.02, 0);
  started=true; userScrolledAt=0;
  if(s.wel && s.wel[k]){
    const ws=s.wel[k];
    ws.classList.add('flash');
    setTimeout(()=>ws.classList.remove('flash'),520);
  } else {
    u.classList.add('flash');
    setTimeout(()=>u.classList.remove('flash'),560);
  }
  playAt(t,true);
});

jumpBtn.addEventListener('click',()=>{
  const rec=SENT[curSent]; if(!rec) return;
  userScrolledAt=0; autoScrollAt=Date.now()+1400;
  const rr=reader.getBoundingClientRect(), er=rec.el.getBoundingClientRect();
  reader.scrollTo({top:Math.max(0,reader.scrollTop+(er.top-rr.top)-rr.height*0.32),behavior:'smooth'});
});

/* keyboard */
window.addEventListener('keydown',e=>{
  if(e.target && (e.target.tagName==='INPUT'||e.target.tagName==='TEXTAREA')) return;
  if(e.code==='Space'){ e.preventDefault(); togglePlay(); }
  else if(e.key==='ArrowLeft'||e.key==='PageUp'){ e.preventDefault(); scrollByPage(-1); }
  else if(e.key==='ArrowRight'||e.key==='PageDown'){ e.preventDefault(); scrollByPage(1); }
  else if(e.key==='Home'){ playAt(0,false); reader.scrollTo({top:0,behavior:'smooth'}); }
  else if(e.key==='Escape'){ closeMenu(); closePanel(); }
});

/* scrub */
function fracFromEvent(e){
  const r=track.getBoundingClientRect();
  const x=(e.touches?e.touches[0].clientX:e.clientX);
  return Math.min(1,Math.max(0,(r.right-x)/r.width));
}
let dragging=false, wasPlaying=false, lastFrac=0;
function scrubStart(e){
  dragging=true; wasPlaying=!act.paused; track.classList.add('drag');
  try{ track.setPointerCapture(e.pointerId); }catch(_){}
  act.pause(); scrubMove(e);
  track.addEventListener('pointermove',scrubMove);
  track.addEventListener('pointerup',scrubEnd);
  track.addEventListener('pointercancel',scrubEnd);
}
function scrubMove(e){
  if(!dragging) return;
  const f=fracFromEvent(e), t=f*TOTAL;
  lastFrac=f; paintProgress(t);
  const r=track.getBoundingClientRect();
  tip.style.insetInlineStart=(f*100).toFixed(2)+'%';
  tip.textContent=fmt(t);
}
function scrubEnd(e){
  if(!dragging) return;
  dragging=false; track.classList.remove('drag');
  track.removeEventListener('pointermove',scrubMove);
  track.removeEventListener('pointerup',scrubEnd);
  track.removeEventListener('pointercancel',scrubEnd);
  try{ track.releasePointerCapture(e.pointerId); }catch(_){}
  const f=(e && e.type!=='pointercancel' && (e.clientX||e.touches)) ? fracFromEvent(e) : lastFrac;
  playAt(f*TOTAL, wasPlaying);
}
track.addEventListener('pointerdown',e=>{ e.preventDefault(); scrubStart(e); });

/* scrolling */
reader.addEventListener('pointerdown',()=>{ userScrolledAt=Date.now(); },{passive:true});
reader.addEventListener('touchstart',()=>{ userScrolledAt=Date.now(); },{passive:true});
reader.addEventListener('wheel',()=>{ userScrolledAt=Date.now(); },{passive:true});
reader.addEventListener('scroll',()=>{
  if(Date.now()>autoScrollAt) userScrolledAt=Date.now();
  updateJump();
  if(!winRaf) winRaf=requestAnimationFrame(()=>{ winRaf=0; updateWindow(false); });
},{passive:true});

/* resume toast */
function showResume(t){
  resumeTxt.textContent='واصلنا من حيث توقفت · '+fmt(t);
  resumeBox.hidden=false;
  resumeGo.onclick=()=>{ hideResume(); started=true; playAt(t,true); };
  resumeStart.onclick=()=>{ hideResume(); playAt(0,false); reader.scrollTo({top:0,behavior:'smooth'}); };
  setTimeout(hideResume,12000);
}
function hideResume(){
  if(resumeBox.hidden) return;
  resumeBox.classList.add('out');
  setTimeout(()=>{ resumeBox.hidden=true; resumeBox.classList.remove('out'); },400);
}

/* ------------------------------------------------------------------ index sheet */
const tocRows=[];
let activeTocRow=null;
function labelFor(t){ const s=SENT[sentIndexFor(t)]; return (s&&s.page? 'صفحة '+ar(s.page)+' · ':'')+fmt(t); }
function goTo(t, scroll){
  playAt(t, !act.paused);
  if(scroll){ userScrolledAt=0; requestAnimationFrame(()=>{ const s=SENT[sentIndexFor(t)]; if(s) scrollToEl(s.el); }); }
}
function buildTocList(){
  tocList.innerHTML='';
  tocRows.length=0;
  let lastPart=-1;
  TOCG.forEach(e=>{
    const pi=partIndexFor(e.g);
    if(pi!==lastPart){
      lastPart=pi;
      const d=document.createElement('div'); d.className='tocpart';
      d.textContent='الجزء '+(HEAD_NAMES[pi]||ar(pi+1));
      tocList.appendChild(d);
    }
    const b=document.createElement('button');
    b.type='button'; b.className='tocrow l'+e.l; b.dataset.g=e.g;
    const nm=document.createElement('span'); nm.className='nm'; nm.textContent=e.t;
    const tm=document.createElement('span'); tm.className='tm'; tm.textContent=fmt(e.g);
    b.appendChild(nm); b.appendChild(tm);
    b.addEventListener('click',()=>{ goTo(e.g+0.05,true); closePanel(); });
    tocList.appendChild(b);
    tocRows.push(b);
  });
}
function markTocRow(){
  const i=tocIndexFor(gt());
  if(i<0) return;
  const row=tocRows[i];
  if(!row || row===activeTocRow) return;
  if(activeTocRow) activeTocRow.classList.remove('on');
  activeTocRow=row; row.classList.add('on');
}
tocSearch.addEventListener('input',()=>{
  const q=tocSearch.value.trim();
  let shown=0;
  tocList.querySelectorAll('.tocpart').forEach(d=>{ d.hidden=!!q; });
  tocRows.forEach(b=>{
    const hit=!q || b.querySelector('.nm').textContent.includes(q);
    b.hidden=!hit; if(hit) shown++;
  });
  if(!shown && q){ /* nothing */ }
});

/* bookmarks */
function loadBm(){ let a=lsGet(K_BM); if(!a) a=lsGet('mbf.bm.v1'); return Array.isArray(a)?a:[]; }
function saveBm(a){ lsSet(K_BM,a.slice(0,60)); }
function addBm(){ const a=loadBm(); a.unshift({t:Math.round(gt()*10)/10, label:labelFor(gt()), ts:Date.now()}); saveBm(a); renderPanel(); }
function delBm(i){ const a=loadBm(); a.splice(i,1); saveBm(a); renderPanel(); }
function mkItem(label, sub, onGo, onDel, active){
  const row=document.createElement('div'); row.className='item'+(active?' active':'');
  const b=document.createElement('button'); b.className='lbl'; b.style.textAlign='start';
  b.textContent=label; b.onclick=onGo; row.appendChild(b);
  const t=document.createElement('span'); t.className='t'; t.textContent=sub; row.appendChild(t);
  if(onDel){ const d=document.createElement('button'); d.className='del'; d.textContent='✕'; d.title='حذف';
    d.onclick=onDel; row.appendChild(d); }
  return row;
}
function renderPanel(){
  const t=gt();
  nowBox.textContent='أنت الآن عند '+labelFor(t);
  bmList.innerHTML='';
  const bms=loadBm();
  if(!bms.length){
    const e=document.createElement('div'); e.className='item'; e.style.color='var(--muted)';
    e.textContent='مفيش بوكماركات لسه.'; bmList.appendChild(e);
  }else{
    bms.forEach((bm,i)=>{
      const ago=Math.round((Date.now()-bm.ts)/60000);
      const sub=ago<60?(ago+' د'):(Math.round(ago/60)+' س');
      bmList.appendChild(mkItem(bm.label, sub,
        ()=>{ goTo(bm.t,true); closePanel(); },
        ()=>delBm(i), i===0));
    });
  }
  markTocRow();
  if(activeTocRow){ try{ activeTocRow.scrollIntoView({block:'center'}); }catch(e){} }
}
function buildQuick(){
  quickRow.innerHTML='';
  const st=restorePos();
  if(st && st.t>15){
    const b=document.createElement('button'); b.textContent='كمّل من آخر موضع · '+fmt(st.t);
    b.onclick=()=>{ goTo(st.t,true); closePanel(); }; quickRow.appendChild(b);
  }
  const i=Math.max(0,tocIndexFor(gt()));
  let next=null;
  for(let k=i+1;k<TOCG.length;k++){ if(TOCG[k].l===1){ next=TOCG[k]; break; } }
  if(next){
    const b=document.createElement('button'); b.textContent='الفصل اللي بعده · '+next.t;
    b.onclick=()=>{ goTo(next.g+0.05,true); closePanel(); }; quickRow.appendChild(b);
  }
}
function openPanel(){
  renderPanel(); buildQuick();
  panel.hidden=false; scrim.hidden=false;
  requestAnimationFrame(()=>{ panel.classList.add('open'); scrim.classList.add('show');
    if(activeTocRow){ try{ activeTocRow.scrollIntoView({block:'center'}); }catch(e){} } });
}
function closePanel(){
  if(panel.hidden) return;
  panel.classList.remove('open'); scrim.classList.remove('show');
  setTimeout(()=>{ panel.hidden=true; scrim.hidden=true; },260);
}
$('tocBtn').addEventListener('click',e=>{ e.stopPropagation(); panel.hidden?openPanel():closePanel(); });
$('panelClose').addEventListener('click',closePanel);
scrim.addEventListener('click',closePanel);
$('bmBtn').addEventListener('click',()=>{
  addBm();
  const btn=$('bmBtn'); btn.classList.add('on'); setTimeout(()=>btn.classList.remove('on'),600);
  const d=document.createElement('div'); d.className='resume'; d.style.zIndex=25;
  d.textContent='اتحفظ بوكمارك · '+labelFor(gt()); document.body.appendChild(d);
  setTimeout(()=>{ d.classList.add('out'); setTimeout(()=>d.remove(),400); },1800);
});
$('bmAdd').addEventListener('click',addBm);
/* force refresh: drop every cache that can serve an old build, keep his place.
   Service worker, Cache API and the parsed-book store go; reading position, bookmarks,
   font size and ambience levels stay. */
function idbClear(){
  return new Promise(res=>{
    try{
      const r=indexedDB.open('mbf-data',1);
      r.onsuccess=()=>{
        try{
          const db=r.result;
          if(!db.objectStoreNames.contains('data')){ res(false); return; }
          const tx=db.transaction('data','readwrite');
          tx.objectStore('data').clear();
          tx.oncomplete=()=>res(true); tx.onerror=()=>res(false);
        }catch(e){ res(false); }
      };
      r.onerror=()=>res(false);
    }catch(e){ res(false); }
  });
}
async function forceRefresh(){
  const btn=$('forceBtn'), lbl=$('forceLbl');
  if(btn) btn.classList.add('busy');
  if(lbl) lbl.textContent='بيحدّث…';
  try{ save(); }catch(e){}
  try{
    if('serviceWorker' in navigator){
      const regs=await navigator.serviceWorker.getRegistrations();
      for(const r of regs){ try{ await r.unregister(); }catch(e){} }
    }
  }catch(e){}
  try{
    if(window.caches && caches.keys){
      const keys=await caches.keys();
      for(const k of keys){ try{ await caches.delete(k); }catch(e){} }
    }
  }catch(e){}
  try{ await idbClear(); }catch(e){}
  try{
    const base=location.pathname;
    await Promise.all(['','style.css','app.js','worker.js'].map(p=>
      fetch(base+p+(p?'?v='+V:''),{cache:'reload'}).catch(()=>null)));
  }catch(e){}
  try{
    const u=new URL(location.href);
    u.searchParams.set('r',String(Date.now()));
    location.replace(u.toString());
  }catch(e){ location.reload(); }
}
$('rfBtn').addEventListener('click',forceRefresh);
$('forceBtn').addEventListener('click',forceRefresh);

/* font size */
const FSS=[1.16,1.30,1.44,1.60];
let fsIdx=1;
function applyFs(){
  document.documentElement.style.setProperty('--fs', FSS[fsIdx]+'rem');
  document.documentElement.style.setProperty('--lh', (fsIdx>=2?2.08:2.02));
  fsDots.innerHTML='';
  FSS.forEach((_,i)=>{ const d=document.createElement('i'); if(i===fsIdx) d.className='on'; fsDots.appendChild(d); });
  lsSet(K_FS,fsIdx);
  requestAnimationFrame(()=>{ updateWindow(true); render(true); });
}
document.querySelectorAll('.fbtn').forEach(b=>{
  b.addEventListener('click',()=>{ fsIdx=Math.max(0,Math.min(FSS.length-1,fsIdx+(+b.dataset.fs))); applyFs(); });
});
const fsSaved=lsGet(K_FS);
if(typeof fsSaved==='number') fsIdx=Math.max(0,Math.min(FSS.length-1,fsSaved));

/* ------------------------------------------------------------------ ambience */
const AMB=[{id:'rain',name:'مطر'},{id:'wind',name:'هوا وشجر'},{id:'sea',name:'بحر'},{id:'night',name:'ليل وصراصير'}];
let actx=null, ambNodes={}, ambVol={rain:0,wind:0,sea:0,night:0};
(function ambInit(){
  const st=lsGet(K_AMB); if(st&&st.vol) AMB.forEach(L=>{ if(typeof st.vol[L.id]==='number') ambVol[L.id]=Math.max(0,Math.min(1,st.vol[L.id])); });
  const host=document.createElement('div'); host.className='sect';
  host.innerHTML='<div class="sect-title">الصوت المحيط</div>';
  AMB.forEach(L=>{
    const row=document.createElement('div'); row.className='ambrow';
    const nm=document.createElement('span'); nm.className='nm'; nm.textContent=L.name;
    const inp=document.createElement('input');
    inp.type='range'; inp.min='0'; inp.max='100'; inp.value=String(Math.round(ambVol[L.id]*100));
    inp.setAttribute('aria-label',L.name);
    inp.addEventListener('input',()=>{ ambVol[L.id]=(+inp.value)/100; ambSet(L.id,ambVol[L.id]); lsSet(K_AMB,{vol:ambVol}); });
    row.appendChild(nm); row.appendChild(inp);
    host.appendChild(row);
  });
  const foot=document.querySelector('#panel .foot');
  if(foot) foot.parentNode.insertBefore(host,foot);
})();
function ambCtx(){
  if(actx) return actx;
  const AC=window.AudioContext||window.webkitAudioContext;
  if(!AC) return null;
  try{ actx=new AC(); }catch(e){ actx=null; }
  return actx;
}
function ambSet(id,v){
  const ctx=ambCtx(); if(!ctx) return;
  if(ctx.state==='suspended'){ try{ ctx.resume(); }catch(e){} }
  let n=ambNodes[id];
  if(!n){
    const el=new Audio(); el.loop=true; el.preload='none'; el.crossOrigin='anonymous';
    el.src=withAudioV(BASE+'audio/ambient/'+id+'.mp3');
    let src=null;
    try{ src=ctx.createMediaElementSource(el); }catch(e){ src=null; }
    const g=ctx.createGain(); g.gain.value=0;
    if(src){ src.connect(g); } else { return; }
    g.connect(ctx.destination);
    n=ambNodes[id]={el,g};
  }
  const target=Math.max(0,Math.min(1,v))*0.5;
  try{ n.g.gain.setTargetAtTime(target, ctx.currentTime, 0.6); }catch(e){ n.g.gain.value=target; }
  if(target>0.001){ if(n.el.paused) n.el.play().catch(()=>{}); }
  else { setTimeout(()=>{ try{ if(n.el.paused) return; n.el.pause(); }catch(e){} },1500); }
}

/* ------------------------------------------------------------------ media session */
function mediaSession(){
  if(!('mediaSession' in navigator)) return;
  try{
    navigator.mediaSession.metadata=new MediaMetadata({
      title:'ممتلئ بالفراغ', artist:'د. عماد رشاد عثمان',
      album:'تأملات حول التعافي من الإدمانات والسلوكيات القهرية'
    });
    const set=(a,f)=>{ try{ navigator.mediaSession.setActionHandler(a,f); }catch(e){} };
    set('play',()=>togglePlay());
    set('pause',()=>togglePlay());
    set('seekbackward',d=>playAt(gt()-(d.seekOffset||15),!act.paused));
    set('seekforward',d=>playAt(gt()+(d.seekOffset||15),!act.paused));
    set('seekto',d=>playAt(d.seekTime||0,!act.paused));
  }catch(e){}
  setInterval(()=>{
    if(!ready || !('mediaSession' in navigator) || !navigator.mediaSession.setPositionState) return;
    try{
      navigator.mediaSession.setPositionState({duration:TOTAL, position:Math.min(TOTAL,gt()), playbackRate:audioRate()});
      if('mediaSession' in navigator && navigator.mediaSession.metadata && TOCG.length){
        const i=tocIndexFor(gt());
        if(i>=0) navigator.mediaSession.metadata.album=TOCG[i].t;
      }
    }catch(e){}
  },5000);
}

/* ------------------------------------------------------------------ boot */
function fail(msg){
  failed=true;
  flow.innerHTML='<div id="boot">مش قادر أحمّل نص الكتاب دلوقتي.<br><span style="font-size:.75rem">'+msg+'</span></div>';
}

async function boot(){
  /* 1. the audio timeline: tiny file, always revalidated so a new narration is picked up */
  let segText='';
  try{
    const r=await fetch('data/segments.js',{cache:'no-cache'});
    if(r.ok) segText=await r.text();
  }catch(e){ log('segments failed',e.message); }
  const segArr=jsonAfter(segText);
  if(Array.isArray(segArr)){
    SEG=segArr.filter(s=>Array.isArray(s)&&s.length>=3).map(s=>[+s[0],+s[1],withAudioV(absUrl(s[2]))]);
    starts=SEG.map(s=>s[0]);
    TOTAL=SEG.length?SEG[SEG.length-1][1]:0;
    ttot.textContent=fmt(TOTAL);
    loadFirst(0);
  }
  log('segments', Math.round(performance.now()-T0), SEG.length);
  const q=hash(segText||String(Date.now()));

  /* 2. the book itself, parsed in a worker */
  let worker=null;
  try{ worker=new Worker('worker.js?v='+V); }catch(e){ worker=null; }
  if(!worker){ fail('متصفح قديم'); return; }
  const onData=(msg)=>{
    if(!msg || !msg.ok){ fail(msg&&msg.error||'خطأ'); return; }
    const tA=performance.now();
    const meta={title:msg.title||'ممتلئ بالفراغ', sub:msg.sub||'', author:msg.author||''};
    assemble(msg);
    window.__sizes=msg.sizes||{};
    /* hand the part a reference to its sentences for the DOM build */
    let si=0;
    parts.forEach(p=>{ p.sentsRef=SENT.slice(si,si+p.count); si+=p.count; });
    buildText(meta);
    ready=true;
    log('text built', Math.round(performance.now()-tA), 'total', Math.round(performance.now()-T0));
    buildTocList(); applyFs(); mediaSession();
    verLine.textContent='البيانات '+q+' · '+parts.length+' أجزاء · '+fmt(TOTAL);

    const m=/#t=(\d+)/.exec(location.hash||'');
    const st=restorePos();
    if(st && st.rate && RATES.indexOf(st.rate)>=0){ elA.playbackRate=st.rate; elB.playbackRate=st.rate; }
    speedLbl.textContent=rateLabel(audioRate());
    if(m){
      const t0=parseFloat(m[1]); started=true; playAt(t0,false);
    }else if(st && st.t>15 && st.t<TOTAL-30){
      playAt(st.t,false); showResume(st.t);
    }else{
      render(true);
    }
    updateWindow(true);
    requestAnimationFrame(()=>{ render(true); updateWindow(true); });
    if(document.fonts && document.fonts.ready) document.fonts.ready.then(()=>{ render(true); updateWindow(true); });
    log('ready', Math.round(performance.now()-T0));
  };
  worker.onmessage=e=>onData(e.data);
  worker.onerror=e=>fail('worker: '+(e.message||'error'));
  worker.postMessage({base:BASE, data:'', q});
}

window.addEventListener('resize',()=>{ setTimeout(()=>{ updateWindow(true); render(true); },150); });
window.addEventListener('pagehide',save);
window.addEventListener('beforeunload',save);
document.addEventListener('visibilitychange',save);
setInterval(()=>{ if(playing) save(); },5000);

/* test + debug handle */
window.MBF={
  ready:()=>ready, failed:()=>failed, total:()=>TOTAL,
  seek:(t,play)=>playAt(t,!!play),
  gt, seg:()=>curSeg, rate:()=>audioRate(),
  toggle:()=>togglePlay(),
  state:()=>{
    const t=gt(), si=sentIndexFor(t), wi=wordIndexFor(t), s=si>=0?SENT[si]:null;
    const hl=document.querySelector('.w.cur');
    return {
      t, si, wi, total:TOTAL, seg:curSeg,
      src:(act.currentSrc||act.src||'').split('/').pop(),
      audioTime:act.currentTime, paused:act.paused, readyState:act.readyState,
      sentText:s?s.text:null, sentA:s?s.a:null, sentPage:s?s.page:null,
      wordText:hl?hl.textContent:null, wordIdx:hl?+hl.dataset.w:null,
      wordT0:(wi>=0&&WT0)?WT0[wi]:null, playing
    };
  },
  words:()=>WT0, sents:()=>SENT, toc:()=>TOCG, segs:()=>SEG,
  hydrateAll:()=>{ hydrateRange(0,SENT.length-1); },
  sizes:()=>window.__sizes||{},
  dom:()=>({nodes:document.getElementsByTagName('*').length, words:document.querySelectorAll('.w').length,
            sents:document.querySelectorAll('.u').length, hydrated:hydrated.size}),
  perf:()=>performance.now()
};

boot();
})();
