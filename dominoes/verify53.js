"use strict";
// Run node dominoes/verify53.js. Full Pell pair periods, no dependencies.
const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53];
const tables=[];
for(let l=3;l<=1021;l+=2){
  if(primes.some(p=>p*p<=l && l%p===0))continue;
  const sign=new Int8Array(l).fill(-1);
  sign[0]=0;
  for(let i=1;i<l;i++)sign[i*i%l]=1;
  let a=0,b=1,table=[];
  do {
    table.push(sign[a]);
    [a,b]=[b,(a+2*b)%l];
  } while(a||b!==1);
  let t=table.indexOf(0,1);
  if(t===-1)t=table.length;
  for(let p of primes)while(t%p===0)t/=p;
  tables.push([l,Int8Array.from(table),sign,t!==1]);
}
const count=Array(17).fill(0), extra=count.slice(), peak=count.slice();
function products(arr){
  let r=[1];
  for(const p of arr){
    const n=r.length;
    for(let a=p;a<=(p===2?16384:p>=31?1:317);a*=p)
      for(let i=0;i<n;i++)r.push(a*r[i]);
  }
  if(!r.every(Number.isSafeInteger))throw Error("range");
  return r;
}
function visit(S,j,Q,lo,hi){
  const d=S.length;
  if(d+primes.length-j<lo)return;
  if(d>=lo){
    const A=products(S.slice(0,5)),B=products(S.slice(5));
    const q=S[d-1],r=d<=5?S.reduce((a,b)=>a*b,1):0;
    const second=d>1 && d<=5 && ((q-1)%(r/q)===0 || (q+1)%(r/q)===0);
    for(let i=0;i<A.length;i++)for(let h=0;h<B.length;h++){
      if(A[i]===1 && B[h]===1 && (r===2||r===7||r===30))continue;
      count[d]++;
      if(second)extra[d]++;
      for(let u=0;u<=(second?1:0);u++){
        const mult=u?q:q===2?2:1;
        let k=0;
        while(k<Q.length){
          const tab=Q[k][1],m=tab.length;
          const value=tab[(A[i]%m)*(B[h]%m)%m];
          if((mult===1?value:value*Q[k][2][mult%Q[k][0]])<0)break;
          k++;
        }
        if(k===Q.length)throw Error("Failed "+[S,A[i],B[h],mult]);
        if(peak[d]<Q[k][0])peak[d]=Q[k][0];
      }
    }
  }
  if(d===hi)return;
  for(let t=j;t<primes.length;t++){
    const p=primes[t];
    const child=Q.map(([l,tab,sign])=>{
      const v=new Int8Array(tab.length);
      for(let x=0;x<v.length;x++)v[x]=tab[x]*tab[x*p%tab.length];
      return [l,v,sign];
    });
    visit(S.concat(p),t+1,child,lo,hi);
  }
}
visit([],0,tables.filter(t=>t[0]<=317),1,5);
visit([],0,tables.filter(t=>t[3]),6,16);
console.log("Primes, checked, extra checks, largest witness");
for(let d=1;d<=16;d++)console.log(d,count[d],extra[d],peak[d]);
if(count.reduce((x,y)=>x+y)!==247726076 || extra.reduce((x,y)=>x+y)!==6093)
  throw Error("unexpected totals");
