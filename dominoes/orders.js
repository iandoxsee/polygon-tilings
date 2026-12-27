"use strict";
// Run with node dominoes/orders.js. No dependencies.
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
    // Prime powers are covered in the earlier note. Treat 30 separately.
    if (m===30) continue;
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
    if (divisors.length<=2) continue;
    const v=m/r, other=r/p;
    let one=false, two=(p-1)%other!==0 && (p+1)%other!==0;
    for(const {q,sign,P} of tests) {
      let value=1;
      for(const d of divisors) {
        value*=P[(v*d)%P.length];
        if (!value) break;
      }
      if (value===-1) one=true;
      if (value*sign[p%q]===-1) two=true;
      if (one && two) { last=Math.max(last,q); break; }
    }
    if (!one || !two) throw Error("unresolved "+m);
    ++checked;
  }
  console.log(limit,checked,last);
}

// Enclose all positive c(j/m) needed for the residual relation check.
// U_{m-1}(a/2) has the m-1 distinct roots 2 cos(j*pi/m).
const D=10n**13n;
function checkRoots(m) {
  function value(z) {
    let prev=0n, current=1n;
    for(let i=1;i<m;i++) {
      const next=z*current-D*D*prev;
      prev=current; current=next;
    }
    return current;
  }
  const intervals=[null];
  let before=3n*D;
  for(let j=1;j<m;++j) {
    // Floating point suggests centers only. The signs and ordering certify them.
    const z=BigInt(Math.round(Number(2n*D)*Math.cos(j*Math.PI/m)));
    const lo=z-10n, hi=z+10n;
    check(hi<before && value(lo)*value(hi)<0n);
    intervals.push([lo,hi]);
    before=lo;
  }
  return intervals;
}
function enclose(j,m) {
  const [lo,hi]=checkRoots(m)[j];
  // If a=2cos(j*pi/m), c is the positive root of c^2-a*c-1.
  const x=Math.cos(j*Math.PI/m);
  const z=BigInt(Math.round(Number(D)*(x+Math.sqrt(1+x*x))));
  const L=z-40n, H=z+40n;
  check(L>D && L*L-lo*L-D*D<0n && H*H-hi*H-D*D>0n);
  return [L,H];
}
function relations() {
  const terms=[[1,4,1],[1,6,1],[1,3,3],[2,7,2],[3,7,2],[11,30,2],[13,30,2]];
  const boxes=terms.map(([j,m,max])=>{
    const [lo,hi]=enclose(j,m);
    return Array.from({length:max+1},(_,i)=>[lo**BigInt(i),hi**BigInt(i),D**BigInt(i)]);
  });
  let count=0;
  function visit(i,a,b,c,d,nonzero) {
    if (i===terms.length) {
      if (nonzero) {check(b<c || d<a); ++count;}
      return;
    }
    const max=terms[i][2];
    for(let e=-max;e<=max;e++) {
      const [L,H,S]=boxes[i][Math.abs(e)];
      if(e<0) visit(i+1,a*S,b*S,c*L,d*H,true);
      else visit(i+1,a*L,b*H,c*S,d*S,nonzero || e>0);
    }
  }
  visit(0,1n,1n,1n,1n,false);
  check(count===39374);
  console.log("Nonzero exponent vectors excluded",count);
}
function distinct() {
  const seven=new Set(), thirty=new Set();
  for(let i=0;i<32;i++){
    const [a,b,c,d,e]=[0,1,2,3,4].map(j=>(i>>j)&1);
    seven.add([a+b,a+c].join());
    thirty.add([a+c,b+d,a+b+e].join());
  }
  check(seven.size===7 && thirty.size===24);
}
distinct();
relations();

norms(1000000);
