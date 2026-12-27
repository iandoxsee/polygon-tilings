"use strict";
// Run with node explorations/balanced.js. See balanced.md.
function search(w) {
 const D=1,U=1, rows=[],keys=new Map(),n=7;
 const all=Array.from({length:n},(_,i)=>i);
 function code(r) {
   let k=r.slice().sort().join('');
   if(!keys.has(k)){
     let c=all.map(()=>0);for(let j of r)c[j]++;
     keys.set(k,rows.length);rows.push({c,l:r.length-2,k});
   }
   return keys.get(k)
 }
 let cert=0,tries=0;
 // A strict test appends the negation of a proposed projection bound.
 // The tableau is only a source of nonnegative integer weights.
 function test(R,strict=false) {
    tries++;
    let m=R.length,L=m+14,a=Array.from({length:L+1},()=>new Float64Array(9)),bs=Array.from({length:L},(_,i)=>7+i),nb=all.slice();
    for(let i=0;i<L;i++){
       let t=a[i]; t[6]=1;
       if(i<m){
         let {c,l}=rows[R[i]];for(let j=0;j<6;j++)t[j]=c[6]-c[j];t[7]=10*D+D*(2*c[6]-l);if(strict&&i==m-1)t[8]=-1
       }else{
         let k=(i-m)>>1,s=(i-m)%2?1:-1;
         for(let j=0;j<6;j++)t[j]=s*((j==k)-(k==6));
         t[7]=10*D+U*(s==1)-2*D*s*(k==6);t[8]=-1
       }
    }
    a[L][6]=-1;let d=1;
    for(let q=0;q<80;q++){
     let p=-1;
     for(let j=0;j<7;j++)if(a[L][j]<0&&(p<0||nb[j]<nb[p]))p=j;
     if(p<0){
       if(a[L][7]>10*D*d||a[L][7]==10*D*d&&a[L][8]>=0)return true;
       let coeff=all.map(()=>0),need=0,usesStrict=false;
       for(let j=0;j<7;j++)if(nb[j]>=7&&nb[j]<7+m){
         let {c,l}=rows[R[nb[j]-7]],v=a[L][j];
         if(!Number.isInteger(v)||v<0||v>1e7)throw Error('weight');
         if(strict && nb[j]===6+m && v>0) usesStrict=true;
         if(Math.abs(l)>5||c.some(x=>Math.abs(x)>5))throw Error('row');
         need+=v*l;
         for(let k=0;k<7;k++)coeff[k]+=c[k]*v
       }
       coeff.sort((x,y)=>y-x);
       let mx=coeff[0]+coeff[1];
       if(need*D>mx||need*D===mx&&(coeff[0]>coeff[6]||usesStrict)){cert++;return false}
       return true
     }
     let b=-1;
     for(let i=0;i<L;i++)if(a[i][p]>0){
       if(b<0){b=i;continue}
       let v=a[i][7]*a[b][p]-a[b][7]*a[i][p]||a[i][8]*a[b][p]-a[b][8]*a[i][p];
       if(v<0||v===0&&bs[i]<bs[b])b=i
     }
     if(b<0)return true;
     let g=a[b][p];
     for(let i=0;i<=L;i++)if(i!==b){
        let t=a[i],v=t[p],e=a[b];for(let j=0;j<9;j++)if(j!==p)t[j]=(t[j]*g-e[j]*v)/d;
        t[p]=-v
     }
     a[b][p]=d;d=g;let z=bs[b];bs[b]=nb[p];nb[p]=z
    }
    return true
 }
 // Edge 2j reads from j to j+1. The odd code reads backwards.
 let adj=all.map(i=>all.filter(j=>w[j]==w[i]).flatMap(j=>[2*j,2*j+1]));
 let left=e=>((e>>1)+e%2)%7,right=e=>((e>>1)+1-e%2)%7;
 // Keep every simple path of length labels between the exposed rays.
 let stars=all.map(i=>adj[(i+6)%7].reduce((T,a)=>{
   T[a]=[];for(let b of adj[i]){
    let x=w[((a>>1)+(a%2?6:1))%7],y=w[((b>>1)+(b%2?1:6))%7],v=T[a][b]=[];
    function go(t,seen,r){
       if(new Set(r).size>3)return;
       if(t===y){v.push(code(r));return}
       for(let j of all){
        let u=w[(j+6)%7],h=w[j];if(t!==u&&t!==h)continue;
        let z=t==u?h:u;if(!seen.includes(z))go(z,seen+z,r.concat(j))
       }
    }
    go(x,x,[i,right(a),left(b)])
   }
   return T
 },[]))
 let opts=[],E=[],cache=new Map();
 function valid(r){
   let k=r.join(',');if(!cache.has(k))cache.set(k,test(r));return cache.get(k)
 }
 function branch(i,r){
   if(i==8){opts.push({E:E.slice(),r});return}
   for(let b of i==7?[E[0]]:adj[i]){
     E[i%7]=b;
     for(let t of stars[i%7][E[i-1]][b]){
       let y=r.includes(t)?r:r.concat(t).sort((x,y)=>x-y);
       if(valid(y))branch(i+1,y)
     }
   }
 }
 for(let b of adj[0]){E[0]=b;branch(1,[])}


 // Check whether all the inequalities for one reading follow.
 function projection(z,flip){
   const I=w==="AABACCB";
   function bound(cs,b){
     const id=rows.length;
     // Append -cs.d > -b, reading indices in reflected order if needed.
     const c=all.map(i=>-cs[flip?(9-i)%7:i]);
     rows.push({c,l:-b});
     const proved=!test(z.r.concat(id),true);
     rows.pop();
     return proved;
   }
   if(I){
     return bound([0,0,1,1,1,0,0],1) &&
            bound([0,0,0,1,1,0,-1],0) &&
            bound([-1,-1,-1,0,0,0,0],-1) &&
            (bound([0,0,0,0,0,3,0],1)||bound([0,0,0,0,1,1,0],1));
   }
   return bound([0,0,1,1,1,1,0],1) &&
          bound([0,0,0,1,2,2,1],2) &&
          (bound([0,0,0,0,0,0,3],1)||bound([0,0,0,0,0,1,1],1));
 }
 let joint=0,reflected=0;
 for(const z of opts){
   const ok=all.map(()=>false);
   for(const y of opts){
     const r=Array.from(new Set([...z.r,...y.r])).sort((a,b)=>a-b);
     if(!valid(r))continue;
     for(const j of all){
       const e=z.E[j];
       if(y.E[e>>1]===2*j+e%2)ok[j]=true;
     }
   }
   if(!ok.every(Boolean))continue;
   joint++;
   if(projection(z,false))continue;
   if(w==="AABBACC" && projection(z,true)){reflected++;continue}
   throw Error("uncovered record "+z.E+" "+z.r.map(t=>rows[t].k));
 }
 return [opts.length,joint,joint-reflected,reflected];
}
for(const w of ["AABACCB","AABBACC"])console.log(w,search(w));
