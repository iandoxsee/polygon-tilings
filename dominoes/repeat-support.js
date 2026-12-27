"use strict";
// Check all exponent choices on 19-smooth radicals skipped in support.cpp.
// Run node dominoes/repeat-support.js.
function prime(q) {
  if(q<2)return false;
  for(let j=2;j*j<=q;j++)if(q%j===0)return false;
  return true;
}
function tables(B) {
  const tests=[];
  for(let q=3;q<=B+1;q+=2){
    if(B%(q-1) && B%(q+1) || !prime(q))continue;
    const sign=new Int8Array(q).fill(-1);
    sign[0]=0;
    for(let i=1;i<q;i++)sign[i*i%q]=1;
    const P=[];
    let a=0,b=1;
    do{
      P.push(sign[a]);
      const t=(a+2*b)%q;
      a=b;b=t;
    }while((a || b!==1) && P.length<=B);
    if(B%P.length===0)tests.push({q,P,sign});
  }
  return tests;
}
const primes=[];
for(let q=2;q<=19;q++)if(prime(q))primes.push(q);
let targets=[];
function collect(ps,r,start){
  if(r%14===0 || r%30===0)targets.push(ps);
  for(let i=start;i<primes.length;i++){
    const p=primes[i];
    if(p>19)break;
    collect(ps.concat(p),r*p,i+1);
  }
}
collect([],1,0);
function passes(ps,B,tests,mark,tag){
  const divisors=[1];
  for(const p of ps){
    const n=divisors.length;
    for(let i=0;i<n;i++)divisors.push(divisors[i]*p);
  }
  const r=divisors.at(-1), p=ps.at(-1), rest=r/p;
  if(!Number.isSafeInteger(r*B))throw Error("range");
  const required=(p-1)%rest===0 || (p+1)%rest===0;
  const stack=[1];
  mark[1]=tag;
  while(stack.length){
    const x=stack.pop();
    // Skip only m=30 itself. Every positive-length product of
    // primes of 30 shares a prime with B if 30 divides B.
    if(!(r===30 && x===1 && B%30===0)){
      let one=false,two=!required;
      for(const {q,P,sign} of tests){
        let v=1;
        for(const k of divisors){
          v*=P[x*k%P.length];
          if(!v)break;
        }
        if(v<0)one=true;
        if(v*sign[p%q]<0)two=true;
        if(one && two)break;
      }
      if(!one || !two)return false;
    }
    for(const f of ps){
      const y=x*f%B;
      if(mark[y]!==tag){mark[y]=tag;stack.push(y);}
    }
  }
  return true;
}
console.log("targets",targets.length);
for(const B of [27720,110880,44928,56000,84672,137280,114240,127680,154560,389760,416640]){
  const mark=new Int32Array(B),tests=tables(B);
  targets=targets.filter((ps,i)=>!passes(ps,B,tests,mark,i+1));
  console.log("period",B,"remaining",targets.length);
  if(!targets.length)break;
}
if(targets.length)throw Error("unresolved "+JSON.stringify(targets.slice(0,10)));
