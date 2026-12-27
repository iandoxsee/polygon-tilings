"use strict";
// Run with node explorations/acute.js. See acute.md for all geometric steps.
function search(w) {
 const D=12,U=11, rows=[],keys=new Map(),n=7;
 const all=Array.from({length:n},(_,i)=>i);
 // An unsigned key records a lower bound on a sum of exterior turns.
 // A minus sign denotes the reverse inequality at an entire vertex.
 function code(r) {
   let k=r.slice().sort().join('');
   if(!keys.has(k)){
     let c=all.map(()=>0);for(let j of r)c[j]++;
     keys.set(k,rows.length);rows.push({c,l:r.length-2,k});
   }
   return keys.get(k)
 }
 let cert=0,tries=0;
 // Linear programming suggests multipliers. Only checked integer
 // combinations of the original inequalities can reject a branch.
 function test(R) {
    tries++;
    let m=R.length,L=m+14,a=Array.from({length:L+1},()=>new Float64Array(9)),bs=Array.from({length:L},(_,i)=>7+i),nb=all.slice();
    for(let i=0;i<L;i++){
       let t=a[i]; t[6]=1;
       if(i<m){
         let {c,l}=rows[R[i]];for(let j=0;j<6;j++)t[j]=c[6]-c[j];t[7]=10*D+D*(2*c[6]-l)
       }else{
         let k=(i-m)>>1,s=(i-m)%2?1:-1;
         for(let j=0;j<6;j++)t[j]=s*((j==k)-(k==6));
         t[7]=10*D+U*(s==1)-2*D*s*(k==6);t[8]=-(s<0)
       }
    }
    a[L][6]=-1;let d=1;
    for(let q=0;q<80;q++){
     let p=-1;
     for(let j=0;j<7;j++)if(a[L][j]<0&&(p<0||nb[j]<nb[p]))p=j;
     if(p<0){
       if(a[L][7]>10*D*d||a[L][7]==10*D*d&&a[L][8]>=0)return true;
       // Only these weights and source rows enter the certificate.
       let coeff=all.map(()=>0),need=0;
       for(let j=0;j<7;j++)if(nb[j]>=7&&nb[j]<7+m){
         let {c,l}=rows[R[nb[j]-7]],v=a[L][j];
         if(c.some(x=>Math.abs(x)>24)||Math.abs(l)>24||!Number.isInteger(v)||v<0||v>1e7)throw Error('weight');
         need+=v*l;
         for(let k=0;k<7;k++)coeff[k]+=c[k]*v
       }
       coeff.sort((x,y)=>y-x);
       let mx=11*coeff[0]+11*coeff[1]+2*coeff[2];
       if(need*D>mx||need*D===mx&&coeff[2]>coeff[6]){cert++;return false}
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
 function opposite(t){
 let k="-"+rows[t].k;
 if(!keys.has(k)){keys.set(k,rows.length);rows.push({c:rows[t].c.map(v=>-v),l:-rows[t].l,k})}
 return keys.get(k)
 }
 // Directed edge 2i goes from i to i+1, and 2i+1 goes backwards.
 // First-ring angle inequalities come from simple paths of lengths.
 let adj=all.map(i=>all.filter(j=>w[j]==w[i]).flatMap(j=>[2*j,2*j+1]));
 let left=e=>((e>>1)+e%2)%7,right=e=>((e>>1)+1-e%2)%7;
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
 let first=[opts.length,tries,cert];
 // Retain all compatible pairs and build the oriented corner graph.
 let joint=[],walk=[];
 for(let z of opts){
   let ok=all.map(()=>false),g=new Int32Array(196);
   function triple(E,j){let a=E[(j+6)%7],b=E[j];return [2*right(a)+1-a%2,2*j,2*left(b)+1-b%2]}
   for(let y of opts){
      let r=Array.from(new Set([...z.r,...y.r])).sort((a,b)=>a-b);
      if(!valid(r))continue;
      for(let j of all){
        let e=z.E[j];if(y.E[e>>1]==2*j+e%2)ok[j]=true;
        let [a,b,c]=triple(y.E,j);g[14*a+b]|=1<<c;g[14*(c^1)+(b^1)]|=1<<(a^1);
      }
   }
   if(!ok.every(Boolean))continue;
   joint.push(z);
   let choices=[];
   for(let j of all){
      let [a,b,c]=triple(z.E,j),avail=new Set(),visited=new Set();
      // Keep repeated pairs. The state includes the angle multiplicities.
      function path(x,y,r){
         let id=code(r);
         let key=196*id+14*x+y;if(visited.has(key)||!valid(z.r.concat(id)))return;visited.add(key);
         if((g[14*x+y]>>a&1)&&(g[14*y+a]>>b&1)&&valid(z.r.concat(id,opposite(id))))avail.add(id);
         if((r.length+1)*(D-U)>2*D)return;
         for(let t=0;t<14;t++)if(g[14*x+y]>>t&1){
           let rr=r.concat(t>>1);
           if(new Set(rr).size<=3)path(y,t,rr)
         }
      }
      path(b,c,[a>>1,b>>1,c>>1]);choices.push([...avail]);if(!avail.size)break;
   }
   // Test all seven exact row sums together, tightest lists first.
   choices.sort((a,b)=>a.length-b.length);
   function join(i,r){
      if(i===7){
        const eq=new Set(r.map(t=>rows[t].k).filter(k=>k[0]==="-").map(k=>k.slice(1)));
        walk.push(projection(w,eq));
        return;
      }
      for(let t of choices[i]){
        let y=r.includes(opposite(t))?r:r.concat(t,opposite(t));
        if(valid(y))join(i+1,y);
      }
   }
   join(0,z.r)
 }
 return [first[0],joint.length,walk.length,walk.filter(x=>x===1).length]
}

// Verify that one of the geometric obstructions applies to every system.
function projection(w,S) {
  const has=(R,...keys)=>keys.every(k=>R.has(k));
  if (w==="AABACCB") {
    if (has(S,"046","133","2244","555")) return 1;
    if (has(S,"0233","144","2233","3333346","555")) return 2;
  } else {
    // Reflection sends vertex i to 2-i modulo seven and exchanges B,C.
    const reflect=k=>[...k].map(i=>(9-Number(i))%7).sort().join("");
    for (const R of [S,new Set([...S].map(reflect))]) {
      if (!has(R,"155","234","666")) continue;
      if (R.has("0044")) return 1;
      if ([...R].some(k=>/^044+5$/.test(k))) return 2;
    }
  }
  throw Error("unclassified system: "+[...S].join(" "));
}
for (const w of ["AABACCB","AABBACC"]) {
  const result=search(w);
  console.log(w,result);
  if (result.slice(0,3).join() !== (w==="AABACCB"?"347,180,3":"296,208,36"))
    throw Error("unexpected enumeration count");
}
