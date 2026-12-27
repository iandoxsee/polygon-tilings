"use strict";
// Exact counts over a period of the small prime divisibility conditions.
const prime=[];
for(let i=2;i<=97;i++)if(prime.every(p=>i%p!==0))prime.push(i);
let W=1n,coefs=[1n,0n,0n,0n,0n,0n];
for(const p of prime.slice(4)){
  W*=BigInt(p);
  coefs=coefs.map((v,i)=>BigInt(p-1)*v+(i?coefs[i-1]:0n));
}
let all=0n,simple=0n;
for(let n=1;n<=210;n++){
  const d=prime.slice(0,4).filter(p=>n%p===0).length;
  for(let j=0;j+d<=5;j++){
    all+=coefs[j];
    if(n%14 && n%30)simple+=coefs[j];
  }
}
W*=210n;
function lower(x){return Number(x*1000000n/W)/10000;}
console.log("Percentages rounded down to 4 decimal places");
console.log("Exact order covered",lower(all));
console.log("Guaranteed simple",lower(simple));
console.log("Repetition criterion covered",lower(simple+W/10n));

let B=1n,phi=1n,num=1n;
for(const p of prime){
  let power=p,e=1;
  while(power<=(p===2?16384:317)){power*=p;e++;}
  B*=BigInt(power);
  phi*=BigInt((power/p)*(p-1));
  num*=BigInt(e+1);
}
if(B%W!==0n)throw Error();
console.log("Period digits and number of divisors",String(B).length,String(num));
let exact=all*(B/W), yes=simple*(B/W);
function visit(start,g,d,weight){
  if(d>=6){
    exact+=weight;
    if(g%14 && g%30)yes+=weight;
  }
  for(let i=start;i<prime.length;i++){
    const p=prime[i];
    if(g*p>1000000)break;
    const cap=p===2?32768:317*p;
    let w=weight;
    for(let k=p;k<=cap && g*k<=1000000;k*=p){
      const div=BigInt(k*p>cap?p-1:p);
      if(w%div!==0n)throw Error("nonintegral weight");
      w/=div;
      visit(i+1,g*k,d+1,w);
    }
  }
}
visit(0,1,0,phi);
console.log("Including the million-order sweep");
console.log("Exact order covered",Number(exact*1000000n/B)/10000);
console.log("Guaranteed simple",Number(yes*1000000n/B)/10000);
console.log("Repetition criterion covered",Number((yes+B/10n)*1000000n/B)/10000);
