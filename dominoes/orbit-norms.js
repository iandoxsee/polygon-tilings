"use strict";
// Run with node dominoes/orbit-norms.js. No dependencies.
function check(b) { if (!b) throw Error("verification failed"); }
function tables() {
  const tests=[];
  for(let q=3;q<2000;q+=2) {
    let d=2;
    while (d*d<=q && q%d) ++d;
    if (d*d<=q) continue;
    const sign=new Int8Array(q).fill(-1);
    sign[0]=0;
    for(let i=1;i<q;i++) sign[i*i%q]=1;
    const P=[];
    let a=0,b=1;
    do {
      P.push(sign[a]);
      const t=(2*b+a)%q;
      a=b; b=t;
    } while(a!==0 || b!==1);
    tests.push({q,sign,P});
  }
  return tests;
}

function norms(limit) {
  const tests=tables();
  let checked=0, last=0;
  for(let m=3;m<=limit;++m) {
    if (m===7 || m===30) continue;
    let r=1,p=1,rem=m;
    const divisors=[1];
    for(let d=2;rem>1;++d) {
      if (d*d>rem) d=rem;
      if (rem%d) continue;
      const h=divisors.length;
      for(let j=0;j<h;j++) divisors.push(divisors[j]*d);
      r*=d; p=d;
      while (rem%d===0) rem/=d;
    }
    const pure=divisors.length===2;
    const v=m/r, other=r/p;
    let one=false, two=pure || (p-1)%other!==0 && (p+1)%other!==0;
    for(const {q,sign,P} of tests) {
      let value=1;
      for(const d of divisors) {
        value*=P[(v*d)%P.length];
        if (!value) break;
      }
      if (value*(pure && p===2?sign[2]:1)===-1) one=true;
      if (value*sign[p%q]===-1) two=true;
      if (one && two) { last=Math.max(last,q); break; }
    }
    if (!one || !two) throw Error("unresolved "+m);
    ++checked;
  }
  check(checked===limit-4);
  console.log(limit,checked,last);
}

norms(1000000);
