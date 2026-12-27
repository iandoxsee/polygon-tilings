"use strict";
// Independent small-board checks for pointwise powers of tiling counts.
// Run node dominoes/moments.js
const p=1000003;
for(let d=2;d*d<=p;d++)if(p%d===0)throw Error("prime");
function power(x,r){
  let y=1;
  while(r){if(r%2)y=y*x%p; x=x*x%p; r=Math.floor(r/2);}
  return y;
}
// Fill one column given the mask already occupied from its left.
function counts(k,n){
  const m=1<<k,edges=Array.from({length:m},()=>[]);
  for(let a=0;a<m;a++){
    function fill(used,b){
      if(used===m-1){edges[a].push(b);return;}
      const f=(~used)&(used+1);
      fill(used|f,b|f);
      if(2*f<m && !(used&(2*f)))fill(used|f|(2*f),b);
    }
    fill(a,0);
  }
  let v=new Int32Array(m),w=new Int32Array(m);
  v[0]=1;
  const ans=[];
  for(let t=0;t<n;t++){
    ans.push(v[0]);w.fill(0);
    for(let a=0;a<m;a++)if(v[a]){
      for(const b of edges[a]){
        w[b]+=v[a];if(w[b]>=p)w[b]-=p;
      }
    }
    [w,v]=[v,w];
  }
  return ans;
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
for(const [k,t,d] of [[6,1,8],[6,2,26],[6,3,56],[6,4,98],[6,5,152],[13,1,112],[13,2,1026]]){
  const seq=counts(k,2*d-1).map(x=>power(x,t));
  const n=rank(seq,d);
  console.log("width, exponent, rank",k,t,n);
  if(n!==d)throw Error("rank");
}
// Check the thirtieth block by explicit enumeration of all five counts.
for(let t=1;t<=12;t++){
  const set=new Set();
  for(let a=0;a<=t;a++)for(let b=0;b<=t;b++)
  for(let c=0;c<=t;c++)for(let d=0;d<=t;d++)for(let e=0;e<=t;e++)
    set.add([a+c,b+d,a+b+e].join(","));
  if(set.size!==(2*t+1)*(4*t*t+3*t+1))throw Error("thirtieths");
}
console.log("Thirtieths passed for exponents 1 through 12");

// Cylinder, with one layer around the circumference. For each edge of
// the cycle, either skip it or add it if both endpoints are free.
function cylinder(m,n){
  const size=1<<m, full=size-1, seq=[1];
  const f=new Int32Array(size);
  f[0]=1;
  const edges=[];
  for(let i=0;i<m;i++){
    const edge=(1<<i)|(1<<((i+1)%m));
    const from=[];
    for(let x=0;x<size;x++)if(!(x&edge))from.push(x);
    edges.push([edge,Int32Array.from(from)]);
  }
  for(let l=1;l<=2*(n-1);l++){
    for(const [edge,from] of edges)for(let i=0;i<from.length;i++){
      const x=from[i], y=x|edge;
      f[y]+=f[x];
      if(f[y]>=p)f[y]-=p;
    }
    f.reverse(); // Complement is occupied in the next layer.
    if(l%2===0)seq.push(f[0]);
  }
  return seq;
}
for(let m=3;m<=15;m+=2){
  const d=m===15?120:2**((m-1)/2);
  const a=cylinder(m,2*d+1),n=rank(a,d+1);
  if(n!==d || (m===15 && (a[1]!==1364 || a[2]!==6323504%p)))throw Error("cylinder");
  console.log("circumference, rank",m,n);
}
