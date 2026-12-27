"use strict";
// Direct rank checks for weighted boards, even cylinders and the full transfer matrix.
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
// Cylinder, with one layer around the circumference. For each edge of
// the cycle, either skip it or add it if both endpoints are free.
function cylinder(m,n){
  const size=1<<m, seq=[1];
  const f=new Int32Array(size);
  f[0]=1;
  const edges=[];
  for(let i=0;i<m;i++){
    const edge=(1<<i)|(1<<((i+1)%m));
    const from=[];
    for(let x=0;x<size;x++)if(!(x&edge))from.push(x);
    edges.push([edge,Int32Array.from(from)]);
  }
  for(let l=1;l<=n-1;l++){
    for(const [edge,from] of edges)for(let i=0;i<from.length;i++){
      const x=from[i], y=x|edge;
      f[y]+=f[x];
      if(f[y]>=p)f[y]-=p;
    }
    f.reverse(); // Complement is occupied in the next layer.
    seq.push(f[0]);
  }
  return seq;
}
for(let m=4;m<=16;m+=2){
  const d=m===14?52:3**Math.floor(m/4)*(m%4?2:1);
  const a=cylinder(m,2*d+1);
  const r=rank(a,d+1);
  console.log("cylinder",m,d,r);
  if(r!==d)throw Error("cylinder");
}
// Fill one column given the mask already occupied from its left.
function counts(k,n,x){
  const m=1<<k,edges=Array.from({length:m},()=>[]);
  for(let a=0;a<m;a++){
    function fill(used,b,v){
      if(used===m-1){edges[a].push([b,v]);return;}
      const f=(~used)&(used+1);
      fill(used|f,b|f,v);
      if(2*f<m && !(used&(2*f)))fill(used|f|(2*f),b,v*x%p);
    }
    fill(a,0,1);
  }
  let v=new Int32Array(m),w=new Int32Array(m);
  v[0]=1;
  const ans=[];
  for(let t=0;t<n;t++){
    ans.push(v[0]);w.fill(0);
    for(let a=0;a<m;a++)if(v[a]){
      for(const [b,u] of edges[a]){
        w[b]+=v[a]*u%p;if(w[b]>=p)w[b]-=p;
      }
    }
    [w,v]=[v,w];
  }
  return ans;
}

let root=0;
while(root<p && root*root%p!==5)root++;
if(root===p)throw Error("no root");
for(const x of [1,2,root,p-root]){
  const a=counts(11,129,x);
  const r=rank(a,65);
  console.log("weight, rank",x,r);
  if(r!==(x<=2?64:56))throw Error("weight");
}

// Trace(T^m) by walking from every incoming mask back to itself.
// Adjacent masks must be disjoint with even-length uncovered runs.
function traces(k,n,weight=1){
  const N=1<<k,adj=Array.from({length:N},()=>[]);
  for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(!(i&j)){
    let x=(N-1)^(i|j);
    let w=1;
    while(x && (x&3)!==1){
      if(x&1)w=w*weight%p;
      x>>=(x&1)?2:1;
    }
    if(!x)adj[i].push([j,w]);
  }
  const ans=new Int32Array(n);
  let v=new Int32Array(N),w=new Int32Array(N);
  for(let start=0;start<N;start++){
    v.fill(0);v[start]=1;
    for(let m=0;m<n;m++){
      ans[m]=(ans[m]+v[start])%p;
      w.fill(0);
      for(let i=0;i<N;i++)if(v[i])for(const [j,u] of adj[i]){
        w[j]+=v[i]*u%p;if(w[j]>=p)w[j]-=p;
      }
      [v,w]=[w,v];
    }
  }
  return Array.from(ans);
}
for(let k=1;k<=8;k++){
  const h=Math.floor(k/2), e=k%2===0;
  const R=k===6?19:3**h;
  const d=2*R-(e?(k===6?6:2**h):0);
  const t=traces(k,Math.max(4*R+1,2*d+4,k===6?236:0));
  const r=rank(t.slice(3),d+1), r2=rank(t.filter((_,m)=>m%2===0),R+1);
  console.log("width, distinct, absolute",k,r,r2);
  if(r!==d || r2!==R)throw Error("transfer");
  if(k===6){
    const u=rank(t.slice(3).map(x=>x*x%p),117);
    console.log("tensor square",u);
    if(u!==116)throw Error("tensor");
  }
}
for(const u of [2,root,p-root]){
  const weighted=traces(6,111,u);
  const distinct=rank(weighted.slice(3),47);
  const absCount=rank(weighted.filter((_,i)=>i%2===0),28);
  console.log("width 6, weight, distinct, absolute",u,distinct,absCount);
  if(distinct!==46 || absCount!==27)throw Error("weighted transfer");
}
