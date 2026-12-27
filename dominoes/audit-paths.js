"use strict";
// Replay for lift97. Work with maximal runs of the permutation x -> ±3x.
// A support with e edges has r-e runs including isolated vertices.
let total=0, tested=0;
for(let p=101;p<=389;p+=2){
  let q=3;
  while(q*q<=p && p%q)q+=2;
  if(q*q<=p)continue;
  const H=(p-1)/2;
  const dir=Array.from({length:3*p},(_,i)=>Math.min(i%p,p-i%p));
  const next=new Int32Array(H+1),prev=new Int32Array(H+1);
  for(let u=1;u<=H;u++){next[u]=dir[3*u];prev[next[u]]=u;}
  const used=new Uint8Array(H+1),s=new Int32Array(6),counts=new Uint8Array(p);
  for(const r of [5,6]){
    const bound=(r===6?2*p:p)**2;
    if(10**(r-1)*6<bound)continue;
    let maxRuns=r;
    while(10**(r-maxRuns)*6**maxRuns<bound)maxRuns--;
    function test(){
      total++; counts.fill(0);
      for(let i=0;i<r;i++){
        counts[dir[2*s[i]]]++;
        for(let j=0;j<i;j++){
          counts[dir[s[i]+s[j]]]++;
          counts[dir[p+s[i]-s[j]]]++;
        }
      }
      for(let h=0;h<=(r===5?1:0);h++){
        if(h)for(let i=0;i<r;i++)counts[s[i]]++;
        let singles=0;
        for(let j=1;j<=H && singles<=4;j++)if(counts[j]===1)singles++;
        if(singles>4)continue;
        tested++;
        // Test even if no labeling of main slots would work.
        for(let m=1;4*m<p;m++){
          let i=1;
          while(i<r && 4*dir[s[i]*m%p]<p)i++;
          if(i===r)return;
        }
        throw Error("no short lift "+[p,r,...s,h]);
      }
    }
    function grow(start,i,runs,limit){
      if(i===r){test();return;}
      if(runs===maxRuns || (maxRuns-runs)*limit<r-i)return;
      for(let a=start;a<=(runs?H:1);a++){
        if(used[prev[a]])continue;
        let v=a,len=0;
        while(i+len<r && len<limit && !used[v]){
          s[i+len++]=v;used[v]=1;
          v=next[v];
          if(used[v])break;
          grow(a+1,i+len,runs+1,runs?limit:len);
        }
        while(len)used[s[i+ --len]]=0;
      }
    }
    grow(1,0,0,r);
  }
}
console.log("Rooted supports, multiplier tests",total,tested);
if(total!==9183486)throw Error("tally");
