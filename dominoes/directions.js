"use strict";
// Run node dominoes/directions.js. No libraries required.
function scan(first,last) {
  let total=0, possible=0;
  for(let p=first;p<=last;p++) {
    let z=2;
    while(z*z<=p && p%z)z++;
    if(z*z<=p)continue;
    const H=(p-1)/2;
    const ray=Array.from({length:3*p},(_,i)=>Math.min(i%p,p-i%p));
    const s=new Int32Array(6), used=new Uint8Array(p);
    const counts=new Uint8Array(p), singles=new Int32Array(5);
    for(let r=5;r<=6;r++) {
      let k=0;
      while(k<r && 10**k*6**(r-k)<(r===6?2*p:p)**2)k++;
      if(k===r)continue;
      function test(){
        total++;
        counts.fill(0);
        // Count unordered pairs for one choice of sign of each target.
        for(let i=0;i<r;i++){
          const x=s[i];
          counts[ray[2*x]]++;
          for(let j=0;j<i;j++){
            counts[ray[x+s[j]]]++;
            counts[ray[p+x-s[j]]]++;
          }
        }
        // For r=5 test both possibilities for a further central coefficient.
        for(let h=0;h<=(r===5?1:0);h++){
          if(h)for(let i=0;i<r;i++)counts[s[i]]++;
          let t=0;
          for(let l=1;l<=H && t<5;l++)if(counts[l]===1)singles[t++]=l;
          if(t>4)continue;
          for(let i=0;i<r;i++)for(let j=i;j<=r;j++){
            const a=s[i], b=j===r?0:s[j];
            let l=0;
            while(l<t && (singles[l]===ray[2*a] || singles[l]===ray[2*b] ||
              singles[l]===ray[a+b] || singles[l]===ray[p+a-b]))l++;
            if(l!==t)continue;
            possible++;
            // A successful short lift excludes this entire set of directions.
            for(let m=1;m<=H;m++){
              let u=0;
              while(u<r && ray[(s[u]*m)%p]*4<p)u++;
              if(u===r)return;
            }
            throw Error("unresolved "+[p,r,k,h,...s.slice(0,r)]);
          }
        }
      }
      // Path lengths are nonincreasing. Normalize the first start to 1.
      const lengths=[];
      function build(j,i,start){
        if(i===r){test();return;}
        const len=lengths[j];
        for(let a=start;a<=(j===0?1:H);a++){
          let t=0;
          for(let x=a;t<len && !used[x];x=ray[3*x]){
            s[i+t]=x; used[x]=1; t++;
          }
          if(t===len)build(j+1,i+t,lengths[j+1]===len && j>0?a+1:1);
          while(t)used[s[i+(--t)]]=0;
        }
      }
      function split(rest,hi,left){
        if(!rest){if(!left)build(0,0,1);return;}
        if(!left)return;
        for(let d=Math.min(hi,rest);d>=1;d--){
          lengths.push(d);
          split(rest-d,d,left-1);
          lengths.pop();
        }
      }
      split(r,r,r-k);
    }
  }
  console.log(first,last,total,possible);
}
scan(101,107);
scan(109,127);
scan(131,389);
