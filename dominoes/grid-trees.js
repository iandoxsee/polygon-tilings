"use strict";
// Grid spanning trees: a Matrix-Tree cofactor and a signed product replay.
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
// Banded elimination on the grid Laplacian with the last row and column deleted.
function grid(k,l){
  const n=k*l-1;
  const a=Array.from({length:n},()=>new Int32Array(n));
  let det=1;
  function edge(i,j){
    a[i][i]++;
    if(j<n){a[j][j]++;a[i][j]=a[j][i]=p-1;}
  }
  for(let i=0;i<n;i++){
    if(i%k!==k-1)edge(i,i+1);
    if(i+k<=n)edge(i,i+k);
  }
  for(let i=0;i<n;i++){
    if(!a[i][i]){ // A zero pivot can widen the band. Fall back to full elimination.
      let u=i+1;
      while(u<n && !a[u][i])u++;
      if(u===n)return 0;
      [a[i],a[u]]=[a[u],a[i]];det=p-det;
      k=n;
    }
    det=det*a[i][i]%p;
    const inv=power(a[i][i],p-2),end=Math.min(n,i+k+1);
    for(let j=i+1;j<end;j++)if(a[j][i]){
      const z=a[j][i]*inv%p;
      for(let h=i;h<end;h++)a[j][h]=(a[j][h]+p-z*a[i][h]%p)%p;
    }
  }
  return det;
}
const seq=Array.from({length:97},(_,i)=>grid(7,i+1));
console.log("grid width 7",seq.slice(0,3),rank(seq,49));
if(rank(seq,49)!==48 || seq[1]!==2911 || seq[2]!==4768673%p)throw Error("grid");
// Width 15. Reduce the signed expansion into F_q[i], i^2=-1.
function signed15(q){
  if(q%4!==3 || (q-1)%30)throw Error("field");
  for(let d=2;d*d<=q;d++)if(q%d===0)throw Error("not prime");
  function pow(x,r){let a=1;while(r){if(r%2)a=a*x%q;x=x*x%q;r>>=1;}return a;}
  let z=1;
  for(let t=2;t<q;t++){
    z=pow(t,(q-1)/30);
    if([6,10,15].every(b=>pow(z,b)!==1))break;
  }
  if(pow(z,30)!==1 || [6,10,15].some(b=>pow(z,b)===1))throw Error("order");
  const f=[];
  for(let j=1;j<15;j++){
    const u=(4+pow(z,j)+pow(z,30-j))%q;
    // roots of X^2-uX+1
    const d=(u*u+q-4)%q,r=pow(d,(q+1)/4),v=(q+1)/2;
    if(!d)throw Error("double");
    const a=r*r%q===d?r:0,b=a?0:r;
    if((a*a-b*b-d)%q!==0)throw Error("square root");
    f.push([[(u+a)%q*v%q,b*v%q],[(u+q-a)%q*v%q,(q-b)*v%q]]);
  }
  const sums=new Map();
  function rec(j,x,y,s){
    if(j===14){
      const k=q*x+y;
      sums.set(k,(sums.get(k)||0)+s);
    }else for(let t=0;t<=1;t++){
      const [a,b]=f[j][t];
      rec(j+1,((a*x-b*y)%q+q)%q,(x*b+y*a)%q,t?-s:s);
    }
  }
  rec(0,1,0,1);
  return [sums.size,Array.from(sums.values()).filter(x=>x%q!==0).length];
}
for(const q of [1000171,1000231]){
  const [all,survive]=signed15(q);
  if(all!==12288 || survive!==10240)throw Error("signed support");
  console.log("grid width 15",q,all,survive);
}
