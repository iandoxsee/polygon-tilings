"use strict";
// Independent signed-slot replay of separate.js. No quotienting sums by sign.
let sets=0,hard=0;
for(let p=31;p<=97;p++){
  let d=2;
  while(d*d<=p && p%d)d++;
  if(d*d<=p)continue;
  const H=(p-1)/2;
  // Direction 1 is always present, so the multipliers lie in 1..floor(p/4).
  const mul=new Int32Array(p);
  for(let a=1;a<=H;a++)for(let m=1;4*m<p;m++){
    const u=m*a%p;
    if(4*u<p || 4*u>3*p)mul[a]|=1<<m;
  }
  const R=[1],S=[1,p-1],cnt=new Uint8Array(p),singles=new Int32Array(8);
  function check(h){
    cnt.fill(0);
    for(let i=0;i<S.length;i++)for(let j=0;j<=i;j++)cnt[(S[i]+S[j])%p]++;
    let l=0;
    for(let v=1;v<p;v++)if(cnt[v]===1){
      if(l===8)return;
      singles[l++]=v;
    }
    const r=R.length;
    for(let i=0;i<r;i++)for(let j=0;j<=i;j++){
      if(i===j && r===6)continue;
      const a=R[i],b=i===j?0:R[j],mains=b?[a,p-a,b,p-b]:[a,p-a,0];
      const target=new Set();
      for(const x of mains)for(const y of mains)target.add((x+y)%p);
      if(singles.subarray(0,l).some(x=>!target.has(x)))continue;
      hard++;
      if(r===5 && !b && cnt[a]===1)continue;
      if(r===5 && b && (cnt[a+b]===1 || cnt[a-b]===1) &&
         (h || cnt[2*a]===1 || cnt[2*b]===1))continue;
      if(!h && b && r>=5){
        const e=S.filter(z=>!mains.includes(z));
        const f=new Uint8Array(p),g=new Uint8Array(p);
        for(const u of e){
          for(const v of mains)f[(u+v)%p]++;
          for(const v of e)if(u>v)g[(u+v)%p]++;
        }
        if(r===5){
          if(f.some((v,z)=>v===1 && !target.has(z) && !e.some(u=>2*u%p===z)))continue;
        }else{
          for(const u of e)f[2*u%p]++;
          const cross=[a+b,a-b,p-a+b,p-a-b];
          const fails=weight=>{
            for(let z=1;z<p;z++){
              const x=f[z]+Number(weight===4 && cross.includes(z));
              const y=g[z]+Number(weight===8 && cross.includes(z));
              if(x===1 || (!x && y===1))return true;
            }
            return false;
          };
          if(fails(4) && fails(8))continue;
        }
      }
      throw Error("possible survivor "+[p,a,b,...S]);
    }
  }
  function visit(next,mask){
    sets++;
    if(!mask){
      check(false);
      if(R.length<6){S.push(0);check(true);S.pop();}
    }
    if(R.length===6)return;
    for(let v=next;v<=H;v++){
      R.push(v);S.push(v,p-v);
      visit(v+1,mask&mul[v]);
      R.pop();S.pop();S.pop();
    }
  }
  visit(2,mul[1]);
  console.log("Through",p,"sets and hard labelings",sets,hard);
}
if(sets!==5556305 || hard!==2504)throw Error("unexpected tally");
