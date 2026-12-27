"use strict";
// Check small widths directly in F_p[T]/(T^2-f). Run node dominoes/examples.js.
// Each row gives n, p, a primitive 2n-th root z, a nonsquare f,
// one root of each quadratic in coordinates (1,T), and expected counts.
const examples = [
  [7,2520127,333711,3,[[1282004,0],[1892693,0],[610691,0]],{"1":8}],
  [14,5040533,3647304,2,[[1456667,0],[4909694,0],[4223273,0],[130838,0],[1586692,4270881],[3977520,0]],{"1":96,"2":16}],
  [30,10800241,9373975,17,[[8630174,0],[4059424,8698082],[9829660,0],[3791807,992941],[8209260,0],[7270584,7757410],[5313607,0],[685500,0],[9027317,0],[7059315,0],[5887054,0],[3120128,0],[10220546,0],[7321464,6529363]],{"1":18432,"2":4096,"3":2048}]
];
function check(ok) { if (!ok) throw Error("example failed"); }
for(const [n,p,z,f,choices,expected] of examples) {
  check(2*p*p < Number.MAX_SAFE_INTEGER && p>2 && p%2===1);
  for(let i=2;i*i<=p;i++) check(p%i!==0);
  function pow(x,k) {
    let a=1;
    for(;k>0;k=Math.floor(k/2)){
      if(k%2) a=a*x%p;
      x=x*x%p;
    }
    return a;
  }
  check(pow(f,(p-1)/2)===p-1);
  check(pow(z,2*n)===1);
  for(let i=1;i<2*n;i++) check(pow(z,i)!==1);
  check(choices.length===Math.floor((n-1)/2));
  const mul=([a,b],[c,d])=>[(a*c+(b*d%p)*f)%p,(a*d+b*c)%p];
  let products=[[1,0]];
  for(let j=1;j<=choices.length;j++){
    const A=(pow(z,j)+pow(z,2*n-j))%p;
    const [u,v]=choices[j-1];
    check(u>=0 && u<p && v>=0 && v<p);
    // The two roots have sum A and product -1.
    const pair=[[u,v],[(A+p-u)%p,(p-v)%p]];
    const [a,b]=mul(...pair);
    check(a===p-1 && b===0);
    products=products.flatMap(t=>pair.map(y=>mul(t,y)));
  }
  if(n%2===0)products.push(...products.map(([a,b])=>[(p-a)%p,(p-b)%p]));
  const counts=new Map();
  for(const [a,b] of products) {
    const id=p*a+b;
    counts.set(id,(counts.get(id)||0)+1);
  }
  const histogram={};
  for(const m of counts.values())histogram[m]=(histogram[m]||0)+1;
  check(JSON.stringify(histogram)===JSON.stringify(expected));
  console.log("Width",n-1,"terms",products.length,"distinct",counts.size,histogram);
}
