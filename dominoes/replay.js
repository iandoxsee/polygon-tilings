"use strict";
// A second implementation for three-primes.js. Run node dominoes/replay.js.
// Work with Pell residues from matrix powers and Euler's criterion.
function assert(ok) {if(!ok)throw Error("replay failed");}
function primes(n) {
  const marked=new Uint8Array(n+1), ans=[];
  for(let i=2;i<=n;i++)if(!marked[i]){
    ans.push(i);
    for(let j=i*i;j<=n;j+=i)marked[j]=1;
  }
  return ans;
}
function field(l) {
  function power(x,k){
    let z=1;
    while(k){if(k&1)z=z*x%l; k>>=1; x=x*x%l;}
    return z;
  }
  // [[a,b],[b,a+2b]] represents a+b(1+sqrt(2)).
  function matrix(k){
    if(!k)return [1,0];
    const [a,b]=matrix(k>>1);
    const c=(a*a+b*b)%l,d=2*b*(a+b)%l;
    return k&1?[d,(c+2*d)%l]:[c,d];
  }
  const period=power(2,(l-1)/2)===1 ? l-1 : 2*(l+1);
  const [a,b]=matrix(period);
  assert(a===1 && b===0);
  const pell=Array.from({length:period},(_,k)=>matrix(k)[1]);
  const chi=Array.from({length:l},(_,k)=>power(k,(l-1)/2));
  return {period,pell,chi,l};
}
const fields=primes(227).filter(p=>p>2).map(field);
const small=primes(1000);
const counts=[0,0,0,0], other=[0,0,0,0];
function inspect(factors,values) {
  const count=factors.length, q=factors[count-1];
  const need=(q-1)%factors[0]===0 || (q+1)%factors[0]===0;
  const h=count===2?factors[0]:factors[0]*factors[1];
  const second=need && ((q-1)%h===0 || (q+1)%h===0);
  if(count===3 && q===5 && values.every(x=>x===1))return;
  counts[count]++;
  if(second)other[count]++;
  let A=false,B=!second;
  for(let f=0;f<fields.length;f++){
    const {l,period,pell,chi}=fields[f];
    let k=1;
    for(let i=0;i<count;i++)k=k*values[i]%period;
    // Evaluate the numerator and denominator of the Mobius quotient separately.
    let top=1,bot=1;
    for(let mask=0;mask<(1<<count);mask++){
      let index=k,plus=true;
      for(let i=0;i<count;i++){
        if(mask>>i&1)index=index*factors[i]%period;
        else plus=!plus;
      }
      if(plus)top=top*pell[index]%l;
      else bot=bot*pell[index]%l;
      if(!top || !bot)break;
    }
    if(top && bot){
      if(chi[top]!==chi[bot])A=true;
      if(q%l && chi[top*q%l]!==chi[bot])B=true;
      if(A && B)return;
    }
  }
  throw Error("no witness for "+factors+" with powers "+values);
}
function pick(start,fs,vs) {
  if(fs.length>1)inspect(fs,vs);
  if(fs.length===3)return;
  for(let i=start;i<small.length;i++){
    const p=small[i], cap=p===2?32768:p*1000;
    fs.push(p);
    for(let t=p;t<=cap;t*=p){
      vs.push(t/p);
      pick(i+1,fs,vs);
      vs.pop();
    }
    fs.pop();
  }
}
pick(0,[],[]);
console.log(counts,other);
assert(counts[2]===66475 && counts[3]===7989001);
assert(other[2]===10152 && other[3]===83140);
