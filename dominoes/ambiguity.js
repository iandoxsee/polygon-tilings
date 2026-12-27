"use strict";
// Run node dominoes/ambiguity.js
function check(p,c,x) {
  const H=(p-1)/2, k=p-c, W=c===4?36*p-8:37*p-11;
  if(c===3 && x%2)return;
  if(Math.max(2*k*x,4*x*(k-x))+(c===4?4:2)*k>W)return;
  if(2*x>=k)throw Error("No unique normalization");
  const r=Math.floor(x/2), center=x%2;
  // Signed nonzero targets, diagonals, main-extra and distinct extra-extra sums.
  const limit=c===4?8:4;
  if(limit+(c+1)*x+x*(x-1)/2-r<p-1)return;
  const min=4*x+(c===4?4:2), zeros=k-x;
  const diagonal=(min+8)*zeros>W;
  const cross=(min+12)*zeros>W;
  const allHits=limit+(c+1)*x>=p-1;
  const ray=Array.from({length:3*p},(_,t)=>Math.min(t%p,p-t%p));
  const extra=new Int32Array(r);
  const count=new Uint8Array(p), allow=new Uint8Array(p), seen=new Uint8Array(p);
  let tested=0, unresolved=0, b;
  function test(){
    tested++;
    count.fill(0); allow.fill(0); seen.fill(0);
    // allow=2 on target, 1 if a single hit may be divisible by 8.
    for(let i=0;i<r;i++){
      const t=extra[i];
      count[ray[t*2]]++;
      if(!diagonal)allow[ray[t*2]]=1;
      count[ray[t+1]]++;count[t-1]++;
      if(b){count[ray[t+b]]++; count[ray[p+t-b]]++;}
      else {count[t]++;allow[t]=1;}
      if(center)seen[t]=1;
      for(let j=0;j<i;j++){
        seen[ray[t+extra[j]]]=seen[t-extra[j]]=1;
      }
    }
    if(center){count[1]++;count[b]++;}
    allow[2]=allow[ray[2*b]]=allow[ray[1+b]]=allow[ray[p+1-b]]=2;
    let full=allHits, multiple=true;
    for(let t=1;t<=H;t++){
      if(allow[t]===2)continue;
      if(!count[t]){
        if(!seen[t])return;
        full=false;
      }
      if(count[t]===1 && cross && !allow[t])multiple=false;
      if(!full && !multiple)return;
    }
    unresolved++;
  }
  function fill(i,start){
    if(i===r){test();return;}
    for(let t=start;t<=H;t++)if(t!==b){extra[i]=t;fill(i+1,t+1);}
  }
  if(c===3){b=0;fill(0,2);}
  else for(b=2;b<=H;b++){
    let inv=1;
    while(ray[(b*inv)%p]!==1)inv++;
    if(b<=inv)fill(0,2);
  }
  console.log(p,c,x,tested,unresolved);
  if(unresolved)throw Error("Unresolved at "+p);
}
for(let p of [59,61,67,71,73,79,83,89,97])
  for(let c of [3,4])for(let x=0;x<=p-c;x++)check(p,c,x);
