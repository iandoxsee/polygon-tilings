"use strict";
// Direct rank checks for even lengths, with different identifications of the edges.
const p=10009;
for(let d=2;d*d<=p;d++)if(p%d===0)throw Error("prime");
function power(x,r){
  let y=1;
  while(r){if(r%2)y=y*x%p; x=x*x%p; r=Math.floor(r/2);}
  return y;
}
// Rank of a leading Hankel matrix over the prime field.
function rank(seq,d){
  const a=Array.from({length:d},(_,i)=>Int32Array.from(seq.slice(i,i+d)));
  let r=0;
  for(let j=0;j<d;j++){
    let u=r;
    while(u<d && !a[u][j])u++;
    if(u===d)continue;
    [a[u],a[r]]=[a[r],a[u]];
    const inv=power(a[r][j],p-2);
    for(let i=r+1;i<d;i++)if(a[i][j]){
      const g=a[i][j]*inv%p;
      for(let t=j;t<d;t++)a[i][t]=(a[i][t]+p-g*a[r][t]%p)%p;
    }
    r++;
  }
  return r;
}
// Use the full transfer matrix with either a path or a cycle of k rows.
function sequences(k,n,ring){
  const N=1<<k,adj=Array.from({length:N},()=>[]),rev=[];
  for(let i=0;i<N;i++){
    let r=0;
    for(let j=0;j<k;j++)r=2*r+((i>>j)&1);
    rev.push(r);
    function add(used,out){
      if(used===N-1){adj[i].push(out);return;}
      const f=(~used)&(used+1);
      add(used|f,out|f);
      if(2*f<N && !(used&(2*f)))add(used|f|(2*f),out);
    }
    add(i,0);
    if(ring && !(i&(1+N/2)))add(i|1|(N/2),0);
  }
  const trace=Array(n).fill(0),twist=Array(n).fill(0);
  let v=new Int32Array(N),w=new Int32Array(N);
  for(let i=0;i<N;i++){
    v.fill(0);v[i]=1;
    for(let m=1;m<=2*n+2;m++){
      w.fill(0);
      for(let a=0;a<N;a++)if(v[a])for(const j of adj[a]){
        w[j]+=v[a];if(w[j]>=p)w[j]-=p;
      }
      [v,w]=[w,v];
      if(m>=4 && m%2===0){
        const t=m/2-2;
        trace[t]=(trace[t]+v[i])%p;
        twist[t]=(twist[t]+v[rev[i]])%p;
      }
    }
  }
  return [trace,twist];
}

const targets=[
  [3,2,3,2],[9,4,5,3],[9,4,9,4],[19,7,13,6],
  [27,8,27,8],[81,16,27,9],[81,16,81,16]
];
for(let k=3;k<=9;k++){
  const t=targets[k-3],res=[];
  for(let j=0;j<4;j+=2){
    const [s,r]=sequences(k,2*t[j]+1,j===2);
    res.push(rank(s,t[j]+1),rank(r,t[j+1]+1));
  }
  console.log("rows, cylinder, Mobius, torus, Klein",k,...res);
  if(t.some((v,i)=>v!==res[i]))throw Error("rank discrepancy");
}
