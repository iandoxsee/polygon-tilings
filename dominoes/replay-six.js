"use strict";
// A second implementation for the six-prime sweep. Run node dominoes/replay-six.js.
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

// Split into the three smallest and three largest primes.
// Precompute the eight-term product for each residue at the small end.
const pool=primes(1500);
const first=[383,479,607,1031,719,887,1399,359,503,263,863,983,1447,1279,839,167];
assert(first.every(x=>pool.includes(x)));
const tests=first.map(field);
const rest=pool.filter(p=>p>2&&p<=600&&!first.includes(p)).map(field);
const small=primes(97);
const powers=small.map(p=>{
  const vs=[];
  for(let x=p;x<=(p===2?32768:317*p);x*=p)vs.push(x/p);
  return vs;
});
const tables=tests.map(({period})=>new Int8Array(period));
function prepare(a,b,c){
  for(let t=0;t<tests.length;t++){
    const {period:B,pell:P,chi,l}=tests[t],cache=tables[t];
    for(let x=0;x<B;x++){
      const u=x*a%B,v=x*b%B,w=u*b%B;
      const left=P[x]*P[u]%l*P[v]%l*P[w]%l;
      const right=P[x*c%B]*P[u*c%B]%l*P[v*c%B]%l*P[w*c%B]%l;
      cache[x]=!left||!right?0:chi[left]===chi[right]?1:-1;
    }
  }
}
function extra(v,ps){
  for(const {period:B,pell:P,chi,l} of rest){
    const factors=[v%B];
    for(const p of ps){
      const n=factors.length;
      for(let i=0;i<n;i++)factors.push(factors[i]*p%B);
    }
    let prod=1;
    for(const k of factors)prod=prod*P[k]%l;
    if(chi[prod]===l-1)return;
  }
  throw Error("No witness");
}
let count=0,fallbacks=0;
function choose(i,j,k){
  const a=small[i],b=small[j],c=small[k];
  prepare(a,b,c);
  const lower=[];
  for(const x of powers[i])for(const y of powers[j])
    for(const z of powers[k])lower.push(x*y*z);
  for(let u=k+1;u<small.length;u++)
  for(let w=u+1;w<small.length;w++)
  for(let h=w+1;h<small.length;h++){
    const d=small[u],e=small[w],f=small[h];
    for(const x of powers[u])for(const y of powers[w])
    for(const z of powers[h]){
      const upper=x*y*z;
      count+=lower.length;
      outer: for(let m=0;m<lower.length;m++){
        const v=upper*lower[m];
        if(!Number.isSafeInteger(v))throw Error("overflow");
        for(let l=0;l<tables.length;l++){
          const P=tables[l],B=P.length;
          const t=v%B,r=t*d%B,s=t*e%B,q=r*e%B;
          const g=P[t]*P[r]*P[s]*P[q];
          if(g*P[t*f%B]*P[r*f%B]*P[s*f%B]*P[q*f%B]===-1)continue outer;
        }
        fallbacks++;extra(v,[a,b,c,d,e,f]);
      }
    }
  }
}
for(let i=0;i<small.length-5;i++)
for(let j=i+1;j<small.length-4;j++)
for(let k=j+1;k<small.length-3;k++)choose(i,j,k);
console.log("Six-prime orders",count,"fallbacks",fallbacks);
assert(count===74280246);
