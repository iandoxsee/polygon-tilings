"use strict";
// Run node dominoes/six-primes.js. No packages required.
// Exactly six distinct base primes in the modulus of the 97 reduction.
// For each test prime, cache character products over all divisors of
// a four-prime radical. Group the orders by their four largest base primes.
function check(x) {if(!x) throw Error("arithmetic check failed");}
function prime(n) {
  if(n<2)return false;
  for(let i=2;i*i<=n;i++)if(n%i===0)return false;
  return true;
}
function table(l){
  check(prime(l)&&l>2);
  const chi=new Int8Array(l).fill(-1);
  chi[0]=0;
  for(let i=1;i<l;i++)chi[i*i%l]=1;
  const P=[];
  let a=0,b=1;
  do{
    P.push(chi[a]);
    [a,b]=[b,(2*b+a)%l];
  }while(a!==0||b!==1);
  return {l,P:Int8Array.from(P)};
}
const primes=[],vs=[],counts=[1,0,0,0,0,0,0];
for(let p=2;p<=97;p++)if(prime(p)){
  const v=[];
  for(let t=1;t<=(p===2?16384:317);t*=p)v.push(t);
  primes.push(p);
  vs.push(v);
  for(let j=6;j>0;j--)counts[j]+=counts[j-1]*v.length;
}
const maxV=vs.map(t=>t[t.length-1]).sort((x,y)=>y-x)
  .slice(0,6).reduce((x,y)=>x*y,1);
check(Number.isSafeInteger(maxV));
// Short periods with large prime factors detect many nonsquares early.
// Any list of odd primes is sound when every order receives a witness.
const fast=[607,1031,263,359,383,2111,1399,479,1447,503,1279,167,1879,719,839,863,887,983];
const tables=fast.map(table);
const other=[];
for(let q=3;q<=1000;q+=2)if(prime(q)&&!fast.includes(q))other.push(table(q));
const levels=[tables.map(t=>t.P)];
for(let k=1;k<=4;k++)levels.push(tables.map(t=>new Int8Array(t.P.length)));
// D_{R*p}(t) = D_R(t) D_R(tp), computed for a full Pell period.
function fold(k,p){
  const src=levels[k-1],dst=levels[k];
  for(let j=0;j<tables.length;j++){
    const a=src[j],b=dst[j],B=a.length;
    for(let x=0;x<B;x++)b[x]=a[x]*a[x*p%B];
  }
}
const hits=new Int32Array(tables.length);
let checked=0,rare=0,last=0;
function slow(v,p){
  rare++;
  for(const {l,P} of other){
    const B=P.length;
    let y=1;
    for(let mask=0;mask<64&&y;mask++){
      let x=v%B;
      for(let i=0;i<6;i++)if(mask>>i&1)x=x*p[i]%B;
      y*=P[x];
    }
    if(y<0){last=Math.max(last,l);return;}
  }
  throw Error("unresolved "+v+" times "+p);
}
function test(a,b,c,d){
  const prefix=[];
  for(const u of vs[a])for(const v of vs[b])
  for(const w of vs[c])for(const z of vs[d])prefix.push(u*v*w*z);
  const tests=levels[4];
  for(let e=1;e<d;e++)for(let f=0;f<e;f++){
    const p=primes[e],q=primes[f],r=p*q;
    for(const u of vs[e])for(const w of vs[f]){
      const h=u*w;
      checked+=prefix.length;
      value: for(let t=0;t<prefix.length;t++){
        const v=prefix[t]*h;
        for(let j=0;j<tests.length;j++){
          const C=tests[j],B=C.length,k=v%B;
          if(C[k]*C[k*p%B]*C[k*q%B]*C[k*r%B]<0){
            hits[j]++;
            continue value;
          }
        }
        slow(v,[primes[a],primes[b],primes[c],primes[d],p,q]);
      }
    }
  }
}
for(let a=5;a<primes.length;a++){
  fold(1,primes[a]);
  for(let b=4;b<a;b++){
    fold(2,primes[b]);
    for(let c=3;c<b;c++){
      fold(3,primes[c]);
      for(let d=2;d<c;d++){
        fold(4,primes[d]);
        test(a,b,c,d);
      }
    }
  }
}
check(checked===counts[6] && checked===rare+hits.reduce((x,y)=>x+y,0));
console.log("Six-prime orders",checked,"fallbacks",rare,"largest fallback prime",last);
console.log("Witness counts in fast-prime order",Array.from(hits));
