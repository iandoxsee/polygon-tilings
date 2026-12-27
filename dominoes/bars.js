"use strict";
// Profile graph for straight 1 x 3 and 3 x 1 bars.
function profile(k){
  const N=2**k,rows=[0],index=new Map([[0,0]]),adj=[];
  function id(x){
    if(!index.has(x)){index.set(x,rows.length);rows.push(x);}
    return index.get(x);
  }
  for(let i=0;i<rows.length;i++){
    const a=rows[i]%N,b=Math.floor(rows[i]/N);
    const list=[];
    function fill(mask,z){
      if(mask===N-1){list.push(id((b|z)+N*z));return;}
      const f=(~mask)&(mask+1);
      fill(mask|f,z|f);
      if(4*f<N && !(mask&(7*f)))fill(mask|(7*f),z);
    }
    fill(a,0);adj.push(list);
  }
  function rev(x){let a=0;for(let i=0;i<k;i++){a=a*2+(x&1);x>>=1;}return a;}
  let dim=0;
  for(const u of rows)if(u<=rev(u%N)+N*rev(Math.floor(u/N)))dim++;
  return [adj,dim];
}

function seq(A,n){
  const out=[];
  let x=Array(A.length).fill(0n),y=x.slice();
  x[0]=1n;
  for(let t=0;t<n;t++){
    out.push(x[0]); y.fill(0n);
    for(let i=0;i<x.length;i++)if(x[i])for(let j of A[i])y[j]+=x[i];
    [x,y]=[y,x];
  }
  return out;
}
// Berlekamp-Massey on a finite prefix.
function bm(s,p){
  s=s.map(x=>Number(x%BigInt(p)));
  function inv(x){
    let r=1;
    for(let i=p-2;i>0;i>>=1){if(i%2)r=r*x%p;x=x*x%p;}
    return r;
  }
  let a=[1],b=[1],d=0,k=1,prev=1;
  for(let i=0;i<s.length;i++){
    let u=s[i];
    for(let j=1;j<=d;j++)u=(u+a[j]*s[i-j])%p;
    if(!u){k++;continue;}
    const z=u*inv(prev)%p,old=a.slice();
    while(a.length<k+b.length)a.push(0);
    for(let j=0;j<b.length;j++)a[j+k]=(a[j+k]+p-z*b[j]%p)%p;
    if(2*d<=i){d=i+1-d;b=old;prev=u;k=1;}else k++;
  }
  return a;
}

function power(x,r){
  let y=1;
  while(r){if(r%2)y=y*x%p; x=x*x%p; r=Math.floor(r/2);}
  return y;
}
// Rank of a leading Hankel matrix over the prime field.
const p=1000003;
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

function check(k){
  const [A,h]=profile(k),s=seq(A,2*h);
  let M=1n,c=[],n=0;
  for(let p=1000003;p<1100000;p+=2){
    let j=2;
    while(j*j<=p && p%j)j++;
    if(j*j<=p)continue;
    const a=bm(s,p),d=a.length-1;
    if(d+1<c.length)continue;
    if(d+1>c.length){c=a.map(()=>0n);M=1n;}
    const P=BigInt(p);
    let inv=1n;
    for(let t=M%P,l=p-2;l;l>>=1){if(l%2)inv=inv*t%P;t=t*t%P;}
    c=c.map((x,i)=>{
      const y=(x+M*((BigInt(a[i])-x)*inv%P))%(M*P);
      return 2n*y>M*P?y-M*P:2n*y< -M*P?y+M*P:y;
    });
    M*=P;n++;
    let valid=true;
    for(let i=d;i<d+h;i++){
      let r=0n;
      for(let j=0;j<=d;j++)if(c[j])r+=c[j]*s[i-j];
      if(r!==0n){valid=false;break;}
    }
    if(valid){
      if(d>h||c[0]!==1n||!c[d])throw Error("order");
      if(rank(s.map(x=>Number(x%1000003n)),d)!==d)throw Error("lower bound");
      console.log(k,A.length,h,d,n,c.at(-1).toString(),Math.max(...c.map(x=>String(x<0n?-x:x).length)));
      return;
    }
  }
  throw Error("no certificate");
}
for(let k=1;k<=12;k++)check(k);
