"use strict";
// A second implementation for the four-prime sweep. Run node dominoes/replay-four.js.
// Work with Pell residues from matrix powers and Euler's criterion.
function assert(ok) {if(!ok)throw Error("replay failed");}
function primes(n) {
  const marked=new Uint8Array(n+1), ans=[];
  for(let i=2;i<=n;i++)if(!marked[i]){
    ans.push(i);
    for(let j=i*i;j<=n;j+=i)marked[j]=1;
  }
  return ans;
}
function field(l) {
  function power(x,k){
    let z=1;
    while(k){if(k&1)z=z*x%l; k>>=1; x=x*x%l;}
    return z;
  }
  // [[a,b],[b,a+2b]] represents a+b(1+sqrt(2)).
  function matrix(k){
    if(!k)return [1,0];
    const [a,b]=matrix(k>>1);
    const c=(a*a+b*b)%l,d=2*b*(a+b)%l;
    return k&1?[d,(c+2*d)%l]:[c,d];
  }
  const period=power(2,(l-1)/2)===1 ? l-1 : 2*(l+1);
  const [a,b]=matrix(period);
  assert(a===1 && b===0);
  const pell=Array.from({length:period},(_,k)=>matrix(k)[1]);
  const chi=Array.from({length:l},(_,k)=>power(k,(l-1)/2));
  return {period,pell,chi,l};
}

// Collapse a product of four Pell characters into two successive pair steps.
// A prime test with any zero factor cannot certify a nonsquare.
const fields=primes(500).filter(p=>p>2).map(field).map(({l,period,pell,chi})=>{
  const sign=Int8Array.from(pell,x=>chi[x]===l-1?-1:chi[x]);
  return {l,period,sign,chi};
});
const small=primes(317);
const powers=small.map(p=>{
  const vs=[];
  for(let x=p;x<=(p===2?32768:317*p);x*=p)vs.push(x/p);
  return vs;
});
let count=0,second=0,witness=0;
for(let i=3;i<small.length;i++){
 const q=small[i];
 for(let j=2;j<i;j++){
  const p=small[j];
  for(let k=1;k<j;k++){
   const r=small[k];
   for(let h=0;h<k;h++){
    const s=small[h],rest=p*r*s,extra=(q-1)%rest===0||(q+1)%rest===0;
    for(const a of powers[i])for(const b of powers[j])
    for(const c of powers[k])for(const d of powers[h]){
      count++;
      if(extra)second++;
      let pass=false,passQ=!extra;
      for(let f=0;f<fields.length;f++){
        const {l,period:B,sign:P,chi}=fields[f];
        const x=(a*b*c*d)%B;
        const y=x*q%B,z=x*p%B,t=y*p%B;
        const xr=x*r%B,yr=y*r%B,zr=z*r%B,tr=t*r%B;
        const u=P[x]*P[y]*P[z]*P[t]*P[xr]*P[yr]*P[zr]*P[tr];
        if(u===0)continue;
        const v=P[x*s%B]*P[y*s%B]*P[z*s%B]*P[t*s%B]*
          P[xr*s%B]*P[yr*s%B]*P[zr*s%B]*P[tr*s%B];
        if(!v)continue;
        if(u!==v)pass=true;
        if(chi[q%l] && (u===v)===(chi[q%l]===l-1))passQ=true;
        if(pass && passQ){witness=Math.max(witness,l);break;}
      }
      assert(pass && passQ);
    }
   }
  }
 }
}
console.log(count,second,witness);
assert(count===20995717);
