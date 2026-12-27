"use strict";
// Positive rational x=a/b with 1<=a,b<=20, a!=b. Square-class filters.
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function power(x,t,p){let y=1;while(t){if(t%2)y=y*x%p;x=x*x%p;t=Math.floor(t/2);}return y;}
const pairs=[];
for(let a=1;a<=20;a++)for(let b=1;b<=20;b++)
  if(a!==b&&gcd(a,b)===1)pairs.push([a,b]);
let tested=0,unknown=0,max=0,resolved=0;
function test(n){
  const h=Math.floor((n-1)/2);
  const all=Array.from({length:h},(_,i)=>i+1);
  const tabs=[];
  let p=1;
  function make(){
    let ok=false;
    while(!ok){
      p+=2*n;
      if(p>=50000000)throw Error("range");
      ok=true;
      for(let i=2;i*i<=p;i++)if(p%i===0){ok=false;break;}
    }
    let z=0,found=false;
    for(let t=2;t<p;t++){
      z=power(t,(p-1)/(2*n),p);
      let w=1,d=0;
      do{w=w*z%p;d++;}while(w!==1);
      if(d===2*n){found=true;break;}
    }
    if(!found)throw Error('no primitive root');
    const sq=new Int8Array(p).fill(-1);sq[0]=0;
    for(let a=1;a<=p/2;a++)sq[a*a%p]=1;
    const roots=[1];
    while(roots.length<2*n)roots.push(roots[roots.length-1]*z%p);
    const A=roots.map((v,i)=>(v+roots[(2*n-i)%(2*n)])%p);
    const W=A.map(a=>a*a%p);
    tabs.push({p,sq,A,W});
  }
  for(const [a,b] of pairs){
    let blocks=[all];tested++;
    // A pair from different square classes cannot survive in the same class.
    for(let l=0;l<16 && blocks.length;l++){
      if(l===tabs.length)make();
      const {p,sq,W}=tabs[l];
      for(let u=1;u<2*n && blocks.length && u<17;u+=2)if(gcd(u,2*n)===1){
        const next=[];
        for(const block of blocks){
          let x=[],y=[],good=true;
          for(const j of block){
            const c=sq[(4*b*b+a*a*W[j*u%(2*n)])%p];
            if(!c){good=false;break;}
            (c===1?x:y).push(j);
          }
          if(!good)next.push(block);
          else { if(x.length>=3)next.push(x); if(y.length>=3)next.push(y); }
        }
        blocks=next;
      }
    }
    // Prove injectivity of the squared subset products on any remaining block.
    for(let l=0;l<64 && blocks.length;l++){
      if(l===tabs.length)make();
      const {p,sq,A}=tabs[l];
      if(b%p===0)continue;
      blocks=blocks.filter(block=>{
        if(block.length>14)return true;
        const S=[1],inv=power(2*b,p-2,p);
        for(let j of block){
          const v=a*A[j]%p, d=(4*b*b+v*v)%p;
          if(sq[d]!==1)return true;
          let y=1;while(y*y%p!==d)y++;
          const w=(v+y)%p*inv%p;
          let len=S.length;
          for(let t=0;t<len;t++)S.push(S[t]*(w*w%p)%p);
        }
        if(new Set(S).size===S.length){
          resolved++;max=Math.max(max,block.length);return false;
        }
        return true;
      });
    }
    if(blocks.length){
      if(unknown<15)console.log(n,a,b,blocks);
      unknown++;max=Math.max(max,...blocks.map(x=>x.length));
    }
  }
}
for(let n=7;n<=501;n++)test(n);
console.log(pairs.length,tested,unknown,max,resolved);
if(pairs.length!==254 || tested!==125730 || unknown)throw Error("incomplete");
