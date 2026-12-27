"use strict";
// Run node explorations/seam-search.js. See seams.md.
// Modes 60, 61 and 62 label the three relaxations, not exact split counts.
// The geometric search follows scalene/segment_search.cpp. Every chosen
// angular query is checked against the placed triangles in license().
function arithmetic(){
  const sides=[];
  for(let i=1;i<=16;i++)for(let j=1;j<=10;j++){
    const k=(80-5*i-8*j)/7;
    if(Number.isInteger(k)&&k>=0)sides.push([i,j,k]);
  }
  let cases=[];
  for(const a of sides)for(const b of sides)for(const c of sides){
    if(a[0]>b[0]||b[0]>c[0])continue;
    const [I,J,K]=a.map((v,i)=>v+b[i]+c[i]);
    const x=26-I,y=26-J;
    const low=38+Math.max(10*x+9*y,2*x+13*y)/7;
    if(low<=61)cases.push([a,b,c,low]);
  }
  const X=[8,5,0],Y=[5,6,1],Z=[2,7,2];
  check(JSON.stringify(cases)===JSON.stringify([
    [Z,X,X,61],[Y,Y,X,61],[Y,X,X,58],[X,X,X,59]
  ]));
  // Tight blocks have no extra cancelling pairs of equal length.
  for(let x=-7;x<=7;x++)for(let y=-7;y<=7;y++){
    const z=(5*x+8*y)/7;
    if(!Number.isInteger(z)||(!x&&!y))continue;
    const s=Math.abs(x)+Math.abs(y)+Math.abs(z)-2;
    check(7*s>=Math.max(10*x+9*y,2*x+13*y));
    if(7*s===10*x+9*y)check(x>=0&&z>=0);
    if(7*s===2*x+13*y)check(y>=0&&z>=0);
  }
}
arithmetic();
const M = 7**7, H = 80*M, S = 2*M*M;
function check(b) { if(!b) throw Error("arithmetic or search invariant failed"); }
function add(p,u,k=1){return [p[0]+k*u[0],p[1]+k*u[1]];}
function sub(p,q){return [p[0]-q[0],p[1]-q[1]];}
function neg(p){return [-p[0],-p[1]];}
function eq(p,q){return p[0]===q[0] && p[1]===q[1];}
function cr(p,q){return p[0]*q[1]-p[1]*q[0];}
function dot(p,q){return p[0]*(2*q[0]+q[1])+p[1]*(q[0]+2*q[1]);}
function unit([x,y],d){
  check(x%d===0 && y%d===0);
  const u=[x/d,y/d];
  check(dot(u,u)===S); return u;
}
function inside([x,y]){return x>=0 && y>=0 && x+y<=H;}
function turn([x,y],a,b,c) {
  const k=a*a+b*b-c*c-40;
  return unit([k*x-80*y,k*y+80*(x+y)],2*a*b);
}
const sides=[5,7,8], angles=new Set();
function prepare(u) {
  if(angles.has(dot([M,0],u)))return;
  angles.add(dot([M,0],u));
  for(const c of sides) {
    const [a,b]=sides.filter(x=>x!==c), w=turn(u,a,b,c);
    if(w[1]>0)prepare(w);
  }
}
prepare([M,0]);
function strict(l,r,d){
  if(eq(l,d)||eq(r,d))return false;
  return cr(l,r)>0 ? cr(l,d)>0 && cr(d,r)>0 : !(cr(r,d)>0&&cr(d,l)>0);
}
function covers(t,p,i) {
  const u=t.d[i], w=sub(p,t.p[i]);
  return cr(u,w)===0 && dot(u,w)>=0 && dot(u,w)<=S*t.l[i];
}
function separate(t,q){
  for(let i=0;i<3;i++){
    const p=t.p[i],u=t.d[i];
    if(cr(u,sub(q.p[0],p))<=0 && cr(u,sub(q.p[1],p))<=0 && cr(u,sub(q.p[2],p))<=0)return true;
  }
  return false;
}
const placed=[];
function remove(fs,p,a,b) {
  for(let i=0;i<fs.length;i++) {
    let [o,l,r]=fs[i];
    if(!eq(o,p))continue;
    if(!(eq(l,a)||strict(l,r,a)) || !(eq(r,b)||strict(l,r,b)))continue;
    fs[i]=fs[fs.length-1];fs.pop();
    if(!eq(l,a))fs.push([p,l,a]);
    if(!eq(r,b))fs.push([p,b,r]);
    return true;
  }
  return false;
}
function update(fs,t){
  const ns=fs.slice();
  for(let i=0;i<3;i++) {
    const p=t.p[i], l=t.d[i], r=neg(t.d[(i+2)%3]), [x,y]=p;
    if(remove(ns,p,l,r))continue;
    let u=y===0?[M,0]:x+y===H?[-M,M]:x===0?[0,-M]:null;
    if(!u)for(const z of placed)for(let k=0;k<3;k++)if(covers(z,p,k))u=neg(z.d[k]);
    if(u){ns.push([p,u,neg(u)]);check(remove(ns,p,l,r));}
    else ns.push([p,r,l]);
  }
  for(let i=0;i<3;i++){
    const p=t.p[i],q=t.p[(i+1)%3],u=t.d[i],v=neg(u);
    for(const [o,a,b] of fs)if(!eq(o,p)&&!eq(o,q)&&covers(t,o,i)){
      if((eq(u,a)||strict(a,b,u))&&(eq(v,b)||strict(a,b,v)))check(remove(ns,o,u,v));
    }
  }
  return ns;
}
function stop(fs,p,u,back){
  let best=Infinity,blocked=false;
  for(const [q,a,b] of fs){
    if(!eq(back?a:b,neg(u)))continue;
    let w=sub(q,p),h=dot(u,w);
    if(cr(u,w)===0&&h>0&&h<best){best=h;blocked=cr(a,b)>0;}
  }
  check(best<Infinity);
  return blocked && best%S===0 ? best/S : 0;
}
const sums=new Set([0]);
for(let i=1;i<=80;i++)if(sides.some(k=>sums.has(i-k)))sums.add(i);
function odd([x,y]){
  let d=7;
  while(x%7===0&&y%7===0){x/=7;y/=7;d--;}
  check(d>=0);return d%2===1;
}

// Independent license for an angular query, including optional segment lengths.
const board={p:[[0,0],[0,H],[H,0]],d:[[0,M],[M,-M],[-M,0]]};
function license(p,u,v,h,k) {
  const r=add(u,v);
  if(!placed.length)check(eq(p,[0,0])&&eq(u,[M,0])&&eq(v,[0,M]));
  check(cr(u,v)>0 && inside(p) && dot(u,u)===S && dot(v,v)===S);
  let left=false,right=false;
  for(let j=-1;j<placed.length;j++){
    const t=j<0?board:placed[j];
    let enters=true;
    for(let i=0;i<3;i++){
      const l=t.p[i],m=t.p[(i+1)%3],w=t.d[i];
      const x=cr(w,sub(p,l));
      if(x<0 || (x===0 && cr(w,r)<0))enters=false;
      if(x!==0 || dot(w,sub(p,l))<0 || dot(w,sub(p,m))>0)continue;
      if(j<0)check(cr(w,u)<=0&&cr(w,v)<=0);
      for(const a of [sub(l,p),sub(m,p)])check(cr(u,a)<=0||cr(a,v)<=0);
      if(cr(w,u)===0&&dot(u,sub(l,p))>0)left=true;
      if(cr(w,v)===0&&dot(v,sub(m,p))>0)right=true;
    }
    if(j>=0)check(!enters);
  }
  check(left&&right);
  function segment(d,L,sign){
    if(!L)return;
    const q=add(p,d,L);
    check(inside(q));
    let barrier=(q[0]===0&&d[0]<0)||(q[1]===0&&d[1]<0)||
                (q[0]+q[1]===H&&d[0]+d[1]>0), length=0;
    for(let j=-1;j<placed.length;j++){
      const t=j<0?board:placed[j];
      for(let i=0;i<3;i++){
        const l=t.p[i],m=t.p[(i+1)%3];
        if(j>=0&&covers(t,q,i)&&t.p.some(z=>sign*cr(d,sub(z,q))>0))barrier=true;
        if(cr(d,sub(l,p))!==0||cr(d,sub(m,p))!==0)continue;
        let a=dot(d,sub(l,p)),b=dot(d,sub(m,p));
        if(sign>0)[a,b]=[b,a];
        length+=Math.max(0,Math.min(L*S,b)-Math.max(0,a));
      }
    }
    check(barrier && length===L*S);
  }
  segment(u,h,1);segment(v,k,-1);
}
function legal(t,splits){
  t.mark=placed.length?placed[placed.length-1].mark:0;

  for(let j=placed.length-1;j>=0;j--){
    const old=placed[j];
    if(!separate(t,old)&&!separate(old,t))return false;
  }
  for(let i=0;i<3;i++) {
    const p=t.p[i], q=t.p[(i+1)%3], u=t.d[i], v=neg(u), n=t.l[i];
    const border=(p[0]===0&&q[0]===0)||(p[1]===0&&q[1]===0)||
                 (p[0]+p[1]===H&&q[0]+q[1]===H);
    if(border){
      const cnt=[0,0,0,0,0,0,0,0,0];
      cnt[n]++;
      for(const r of placed)for(let k=0;k<3;k++)if(eq(r.d[k],u)&&cr(u,sub(r.p[k],p))===0)cnt[r.l[k]]++;
      if(cnt[5]<=8&&cnt[8]<=5&&cnt[7]===0)continue;
      if(splits===60&&cnt[5]<=5&&cnt[8]<=6&&cnt[7]<=1)continue;
      if(splits===62&&[[5,6,1],[2,7,2],[13,1,1],[10,2,2],[4,4,4],[7,3,3]]
           .some(([a,b,c])=>cnt[5]<=a&&cnt[8]<=b&&cnt[7]<=c))continue;
      return false;
    }
    for(const r of placed)for(let k=0;k<3;k++){
      if(!eq(r.d[k],v))continue;
      const a=r.p[(k+1)%3], b=r.p[k];
      if(cr(u,sub(a,p))!==0||dot(u,sub(b,p))<=0||dot(u,sub(a,q))>=0)continue;
      if(eq(a,p)&&eq(b,q))continue;
      const pos=((u[0]-u[1])%3+3)%3===1;
      const m=r.l[k], A=pos?n:m, B=pos?m:n;
      if(splits===62) {
        if(A===7||A===B||B===5)return false;
        continue;
      }
      // Carry one permitted exceptional line, through p in direction u.
      if(A===7||A===B||B===5&&(splits===60||odd(u))||B===8&&!odd(u)){
        if(!t.mark)t.mark={p,u};
        if(cr(t.mark.u,u)!==0||cr(t.mark.u,sub(p,t.mark.p))!==0)return false;
      }
    }
  }
  return true;
}
let calls,deep;
function visit(fs,splits) {
  calls++;
  deep=Math.max(deep,placed.length);
  check(placed.length<160);
  let query,best=null,score=Infinity;
  for(const [p,u,v] of fs){
    if(cr(u,v)<=0)continue;
    if(!angles.has(dot(u,v))){license(p,u,v,0,0);return;}
    const B=stop(fs,p,u,false),E=stop(fs,p,v,true);
    if(!sums.has(B)||!sums.has(E)){license(p,u,v,B,E);return;}
    const good=[];
    for(const a of sides)for(const b of sides){
      if(a===b || (!placed.length&&a!==8) || B&&!sums.has(B-a))continue;
      const c=20-a-b,w=turn(u,a,b,c);
      if(eq(w,v)){if(E&&!sums.has(E-b))continue;}
      else if(cr(w,v)<=0 || !angles.has(dot(w,v)))continue;
      const q=add(p,u,a),r=add(p,w,b);
      if(!inside(q)||!inside(r))continue;
      const t={p:[p,q,r],d:[u,unit(sub(r,q),c),neg(w)],l:[a,c,b]};
      if(legal(t,splits))good.push(t);
    }
    if(!good.length){license(p,u,v,B,E);return;}
    const s=good.length===1?0:20*(p[0]+p[1])+H*good.length;
    if(s<score){best=good;score=s;query=[p,u,v,B,E];}
    if(score===0)break;
  }
  check(best!==null);license(...query);
  for(const t of best){
    const ns=update(fs,t);
    placed.push(t);visit(ns,splits);placed.pop();
  }
}
for(const [n,count,depth] of [[60,48441,135],[61,43778,135],[62,30187,134]]){
  calls=deep=0;
  visit([[[0,0],[M,0],[0,M]],[[H,0],[-M,M],[-M,0]],[[0,H],[0,-M],[M,-M]]],n);
  console.log(n,calls,deep);
  check(calls===count && deep===depth);
}
