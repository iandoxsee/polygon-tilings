"use strict";
// Independent signed-residue replay of the first-power discrepancy search.
// No swapping the main labels. Diagonal hits are allowed to vanish freely.
let total=0, margin=Infinity;
for(let p=59;p<=97;p++){
  let d=2;
  while(d*d<=p && p%d!==0)d++;
  if(d*d<=p)continue;
  let tested=0;
  const seen=new Uint8Array(p), hits=new Uint8Array(p), mixed=new Uint8Array(p);
  for(const c of [3,4]){
    const k=p-c,D=c===3?2:4,U=c===3?37*p-11:36*p-8;
    for(let x=0;x<=k;x++){
      if(2*k*x+D*k>U || 4*x*(k-x)+D*k>U)continue;
      if(2*x>=k)throw Error("ambiguous normalization");
      if(c===3 && x%2)continue;
      const targets=c===3?4:8;
      if(2*(p-1-targets-(c+1)*x)>x*(x-1)-2*Math.floor(x/2))continue;
      // Include differences between nonzero main slots and all extras.
      const gap=(k-x)*(4*x+D+12)+D*x-U;
      if(gap<=0)throw Error("a halved extra might be even");
      margin=Math.min(margin,gap);
      for(let b=c===3?0:2;b<=(c===3?0:(p-1)/2);b++){
        const C=b?[1,p-1,b,p-b]:[0,1,p-1];
        const E=x%2?[0]:[];
        const special=new Uint8Array(p);
        for(const a of C)for(const u of C)special[(a+u)%p]=1;
        const outside=[];
        for(let z=1;z<p;z++)if(!special[z])outside.push(z);
        function check(){
          tested++;
          seen.fill(0);hits.fill(0);mixed.fill(0);
          for(let i=0;i<x;i++){
            const e=E[i];
            hits[2*e%p]++;
            for(let j=0;j<i;j++)seen[(e+E[j])%p]=1;
            for(let j=0;j<c;j++){
              const z=(e+C[j])%p;
              hits[z]++;
              if(C[j])mixed[z]=1;
            }
          }
          let even=true,odd=true;
          for(let i=0;i<outside.length;i++){
            const z=outside[i];
            if(!hits[z]){
              if(!seen[z])return;
              odd=false;
            }
            if(hits[z]===1 && mixed[z])even=false;
            if(!even && !odd)return;
          }
          throw Error("survivor "+[p,c,b,...E]);
        }
        function choose(start){
          if(E.length===x){check();return;}
          for(let s=start;2*s<p;s++)if(s!==b){
            E.push(s,p-s);
            choose(s+1);
            E.pop();E.pop();
          }
        }
        choose(2);
      }
    }
  }
  total+=tested;
  console.log(p,tested);
}
console.log("Total, smallest margin",total,margin);
if(total!==37032255 || margin!==24)throw Error("unexpected tally");
