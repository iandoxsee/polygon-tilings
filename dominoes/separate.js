"use strict";
// Run node dominoes/separate.js
function search(p) {
  const H=(p-1)/2, ray=Array.from({length:3*p},(_,t)=>Math.min(t%p,p-t%p));
  const s=new Int32Array(6), count=new Uint8Array(p), single=new Int32Array(5);
  let sets=0, filtered=0, hard=0, unresolved=0;
  function test(r){
    sets++;
    count.fill(0);
    for(let i=0;i<r;i++){
      count[ray[2*s[i]]]++;
      for(let j=0;j<i;j++){
        count[ray[s[i]+s[j]]]++;
        count[s[i]-s[j]]++;
      }
    }
    let long=false;
    for(let h=0;h<=(r===6?0:1);h++){
      if(h)for(let i=0;i<r;i++)count[s[i]]++;
      let t=0;
      for(let x=1;x<=H && t<5;x++)if(count[x]===1)single[t++]=x;
      if(t>4)continue;
      for(let i=0;i<r;i++)for(let j=i+1;j<=(r===6?r-1:r);j++){
        const a=s[i], b=j===r?0:s[j];
        const A=ray[2*a], B=ray[2*b], U=ray[a+b], V=ray[p+a-b];
        let f=0;
        while(f<t && (single[f]===A || single[f]===B ||
              single[f]===U || single[f]===V))f++;
        if(f<t)continue;
        filtered++;
        if(!long){
          for(let m=1;m<=H;m++){
            let u=0;
            while(u<r && 4*ray[(m*s[u])%p]<p)u++;
            if(u===r)return;
          }
          long=true;
        }
        hard++;
        if(r===5 && !b && count[a]===1)continue;
        if(r===5 && b && (h||t>=2) && (count[U]===1||count[V]===1))continue;
        if(r>=5 && b && !h){
          const light=new Uint8Array(H+1), heavy=new Uint8Array(H+1);
          for(let l=0;l<r;l++)if(l!==i && l!==j){
            const x=s[l];
            if(r===6)light[ray[2*x]]++;
            else heavy[ray[2*x]]++;
            for(const y of [a,b]){
              light[ray[x+y]]++;light[ray[p+x-y]]++;
            }
            for(let u=0;u<l;u++)if(u!==i && u!==j){
              heavy[ray[x+s[u]]]++;heavy[x-s[u]]++;
            }
          }
          if(r===5){
            if(light.some((v,x)=>v===1 && x!==A && x!==B && x!==U && x!==V &&
               !s.slice(0,r).some(y=>ray[2*y]===x)))continue;
          }else{
            let valid=false;
            for(const residual of [light,heavy]){
              residual[U]++;residual[V]++;
              if(!light.some((v,x)=>v===1 || (v===0 && heavy[x]===1)))valid=true;
              residual[U]--;residual[V]--;
            }
            if(!valid)continue;
          }
        }
        unresolved++;
      }
    }
  }
  function build(i,r,start){
    if(i===r){test(r);return;}
    for(let t=start;t<=H-r+i+1;t++){s[i]=t;build(i+1,r,t+1);}
  }
  s[0]=1;
  for(let r=1;r<=6;r++)build(1,r,2);
  console.log(p,sets,filtered,hard,unresolved);
  if(unresolved)throw Error("Unresolved at "+p);
}
for(const p of [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97])search(p);
