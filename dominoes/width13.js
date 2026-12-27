"use strict";
// Run node dominoes/width13.js. Coefficients in increasing powers of x.
function check(ok) { if(!ok)throw Error("verification failed"); }
// Arithmetic in Z[z] with Phi_14(z)=0.
function c(n){return [BigInt(n),0n,0n,0n,0n,0n];}
function add(a,b){return a.map((v,i)=>v+b[i]);}
function sub(a,b){return a.map((v,i)=>v-b[i]);}
function mul(a,b){
  const d=Array(11).fill(0n);
  for(let i=0;i<6;i++)for(let j=0;j<6;j++)d[i+j]+=a[i]*b[j];
  for(let i=10;i>=6;i--)for(let j=1;j<=6;j++)d[i-j]+=j%2?d[i]:-d[i];
  return d.slice(0,6);
}
function integer(b){check(b.slice(1).every(x=>x===0n));return b[0];}
const z=[c(1),[0n,1n,0n,0n,0n,0n]];
while(z.length<=14)z.push(mul(z[1],z.at(-1)));
check(integer(z[14])===1n);
const b=Array.from({length:6},(_,i)=>add(c(4),add(z[i+1],z[13-i])));
function rows(t0,t1,n){
  const out=[b.map(()=>c(t0)),b.map(x=>sub(x,c(t1)))];
  for(let i=2;i<n;i++)out.push(b.map((x,j)=>sub(mul(x,out[i-1][j]),out[i-2][j])));
  return out;
}
// Candidate denominator from the power sums. The later checks certify it.
const prod=a=>integer(a.reduce(mul,c(1)));
const S=rows(2,0,57).map(a=>prod(a)-prod([a[0],a[2],a[4]]));
const Q=[1n];
for(let k=1;k<=56;k++){
  const t=Q.reduce((s,q,i)=>s-q*S[k-i],0n);
  check(t%BigInt(k)===0n); Q.push(t/BigInt(k));
}
// 120 coefficients suffice given the classical degree-64 upper bound.
const A=rows(1,1,120).map(prod);
const coeff=A.map((_,j)=>Q.reduce((t,q,i)=>i<=j?t+q*A[j-i]:t,0n));
check(coeff.slice(56).every(x=>x===0n));
const P=coeff.slice(0,56);
check(P.at(-1)!==0n && Q.at(-1)!==0n);
// The 56 by 56 Hankel matrix has full rank modulo 1009.
const p=1009;
for(let i=2;i*i<=p;i++)check(p%i!==0);
const H=Array.from({length:56},(_,i)=>A.slice(i,i+56).map(x=>Number(x%1009n)));
for(let i=0;i<56;i++) {
  let j=i;
  while(j<56 && !H[j][i])j++;
  check(j<56);
  [H[i],H[j]]=[H[j],H[i]];
  for(let k=i+1;k<56;k++){
    const t=H[k][i];
    for(let h=i;h<56;h++)H[k][h]=(H[k][h]*H[i][i]-t*H[i][h])%p;
  }
}
console.log("Initial terms",A.slice(0,13).join(","));
console.log("P",P.join(","));
console.log("Q",Q.join(","));
