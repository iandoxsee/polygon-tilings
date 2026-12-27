"use strict";
// Lower bounds on the number of distinct products for three exceptional cycles.
// All products are computed in F_p[i], with p = 3 mod 4 and p < 60 million.
function cycle(k,p) {
  if(p>=60000000 || p%4!==3 || (p-1)%(k%2?2*k:k))throw Error("field");
  for(let d=2;d*d<=p;d++)if(p%d===0)throw Error("not prime");
  function pow(x,r){let a=1;while(r){if(r%2)a=a*x%p;x=x*x%p;r>>=1;}return a;}
  const n=k%2?2*k:k;
  let z=1;
  for(let t=2;t<p;t++){
    z=pow(t,(p-1)/n);
    let j=1;
    while(j<=n && pow(z,j)!==1)j++;
    if(j===n)break;
  }
  if(pow(z,n)!==1)throw Error("power");
  for(let j=1;j<n;j++)if(pow(z,j)===1)throw Error("order");
  function mul([x,y],[a,b]){
    return [((a*x-b*y)%p+p)%p,(x*b+y*a)%p];
  }
  function pair(j){
    const u=(4+pow(z,j)+pow(z,n-j))%p;
    const d=(u*u+p-4)%p,r=pow(d,(p+1)/4),v=(p+1)/2;
    if(!d)throw Error("double");
    const a=r*r%p===d?r:0,b=a?0:r;
    if((a*a-b*b-d)%p!==0)throw Error("square root");
    return [[(u+a)%p*v%p,b*v%p],[(u+p-a)%p*v%p,(p-b)*v%p]];
  }
  function products(first,twist){
    const choice=[];
    for(let j=first;j<n/2;j+=2){
      const [x,y]=pair(j),m=k%2 || !j?1:2;
      const a=[ [1,0],x,mul(x,x) ],b=[ [1,0],y,mul(y,y) ];
      const list=[];
      for(let i=-m;i<=m;i+=twist?2:1)list.push([i,i<0?b[-i]:a[i]]);
      choice.push(list);
    }
    const seen=new Set();
    function rec(j,v,sum){
      if(j===choice.length){
        if(first || sum%2)seen.add(p*v[0]+v[1]);
        return;
      }
      for(const [i,x] of choice[j])rec(j+1,mul(v,x),sum+i);
    }
    rec(0,[1,0],0);
    return seen;
  }
  const P=products(1,false),A=k%2?new Set():products(0,false);
  const K=products(k%2,true);
  let intersection=0;
  for(const x of P)if(A.has(x))intersection++;
  return [A.size,P.size,intersection,A.size+P.size-intersection,K.size];
}

// rows, prime, expected even-only list size (0 for odd rows), second list,
// intersection, torus order, Klein order
for(const [k,p,...expected] of [
  [14,50000063,147,125,1,271,38],
  [15,50000131,0,1755,0,1755,120],
  [30,50000131,117188,46125,2,163311,4374]
]){
  const a=cycle(k,p);
  if(a.some((x,i)=>x!==expected[i]))throw Error("support");
  console.log(k,p,...a);
}

function histogram(d){
  const groups=new Map();
  for(let n=0;n<3**d;n++){
    let u=n,m=1,s=1;
    const v=[];
    for(let i=0;i<d;i++){
      let t=(u%3)-1;u=Math.floor(u/3);v.push(t);
      if(!t)m*=2;
      s*=t;
    }
    const [a,b,c,h,e]=v;
    const key=(d===3?[a+b,a+c]:[a+c,b+h,a+b+e]).join(",");
    const [M,D]=groups.get(key)||[0,0];
    groups.set(key,[M+m,D+s]);
  }
  const hist={};let x=0,y=0;
  for(const [M,D] of groups.values()){
    const t=d===3?Math.abs(D):0;
    x+=M*M;y+=t*t;
    const key=[M,t].join(",");
    hist[key]=(hist[key]||0)+1;
  }
  if(x!==(d===3?346:20988)||y!==(d===3?6:0))throw Error("moment");
  console.log("block",d,hist,x,y);
}
histogram(3);histogram(5);
