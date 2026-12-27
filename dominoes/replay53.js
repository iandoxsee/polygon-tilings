"use strict";
// Independent verification for the 53 modulus. Run node dominoes/replay53.js.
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


const base=primes(53);
const powers=base.map(p=>{
  const vals=[];
  for(let x=p;x<=(p===2?32768:p>=31?p:317*p);x*=p)vals.push(x/p);
  return vals;
});
const list=primes(1500).slice(1);
const all=list.map(field);
const first=[383,479,607,1031,719,887,1399,359,503,263,863,983,1447,1279,839,167];
const tests=first.map(l=>all[list.indexOf(l)]);
// Work with matrix powers for each auxiliary prime. Sign the Pell
// residue using Euler's criterion. Use full periods, including zeros.
const stack=[tests.map(({pell,chi,l})=>Int8Array.from(pell,x=>
  chi[x]===l-1?-1:chi[x]))];
for(let k=1;k<=14;k++)stack.push(tests.map(t=>new Int8Array(t.period)));
function add(k,p){
  for(let i=0;i<tests.length;i++){
    const src=stack[k-1][i],out=stack[k][i];
    let j=0;
    for(let x=0;x<src.length;x++){
      out[x]=src[x]*src[j];
      j=(j+p)%src.length;
    }
  }
}
let n=0,rare=0,second=0,last=0;
const seen=Array(17).fill(0),hits=Array(16).fill(0);
function literal(a,b,ps){
  const q=ps[ps.length-1];
  // Once the product exceeds q+1, it cannot divide either neighbor.
  const rest=ps.slice(0,-1).reduce((x,y)=>Math.min(q+2,x*y),1);
  let one=false,two=ps.length===1 || ((q-1)%rest!==0 && (q+1)%rest!==0);
  if(!two)second++;
  for(const {period:B,pell:P,chi,l} of all){
    const factors=[(a%B)*(b%B)%B];
    for(const p of ps){
      const m=factors.length;
      for(let i=0;i<m;i++)factors.push(factors[i]*p%B);
    }
    let prod=q===2?2:1;
    for(const k of factors)prod=prod*P[k]%l;
    if(chi[prod]===l-1)one=true;
    if(chi[prod*q%l]===l-1)two=true;
    if(one&&two){last=Math.max(last,l);return;}
  }
  throw Error("Unresolved "+a+"*"+b+" with "+ps);
}
function products(mask,start,end){
  let a=[1];
  for(let j=start;j<end;j++)if(mask>>j&1){
    const b=[];
    for(const x of a)for(const y of powers[j])b.push(x*y);
    a=b;
  }
  return a;
}
// Orders sharing a support on the first 14 primes are grouped together.
// Appending 47 and/or 53 adds no prime powers. A negative product
// of four entries then certifies a witness for the full support.
function certify(mask,depth){
  const A=products(mask,0,2),H=products(mask,2,14),C=stack[depth];
  assert(A.every(Number.isSafeInteger)&&H.every(Number.isSafeInteger));
  for(let extra=0;extra<4;extra++){
    const bits=mask+(extra<<14);
    if(!bits)continue;
    const ps=base.filter((_,i)=>bits>>i&1);
    const d=ps.length;
    n+=A.length*H.length;
    seen[d]+=A.length*H.length;
    for(const b of H){
      outer: for(let m=0;m<A.length;m++){
        const a=A[m];
        if(d<=4){
          if(a*b===1&&(bits===1||bits===8||bits===7))continue;
          literal(a,b,ps);continue;
        }
        for(let i=0;i<tests.length;i++){
          const D=C[i],B=D.length,x=(a%B)*(b%B)%B;
          let z=D[x];
          if(extra&1)z*=D[x*47%B];
          if(extra&2)z*=D[x*53%B];
          if(extra===3)z*=D[x*2491%B];
          if(z===-1){hits[i]++;continue outer;}
        }
        rare++;literal(a,b,ps);
      }
    }
  }
}
function visit(mask,i,k){
  if(i<0){certify(mask,k);return;}
  visit(mask,i-1,k);
  add(k+1,base[i]);
  visit(mask+(1<<i),i-1,k+1);
}
visit(0,13,0);
assert(n+1===powers.reduce((x,y)=>x*(y.length+1),1));
assert(n+1===247726080);
console.log("By prime count before excluding 2,7,30",seen);
console.log("Orders checked",n-3,"extra tests",second,"fallbacks",rare,"largest direct witness",last);
console.log("Fast counts",hits);
