"use strict";
// Run with node dominoes/five-primes.js. No dependencies.
function check(b) { if (!b) throw Error("verification failed"); }
function tables() {
  const tests=[];
  for(let q=3;q<2000;q+=2) {
    let d=2;
    while (d*d<=q && q%d) ++d;
    if (d*d<=q) continue;
    const sign=new Int8Array(q).fill(-1);
    sign[0]=0;
    for(let i=1;i<q;i++) sign[i*i%q]=1;
    const P=[];
    let a=0,b=1;
    do {
      P.push(sign[a]);
      const t=(2*b+a)%q;
      a=b; b=t;
    } while(a!==0 || b!==1);
    tests.push({q,sign,P});
  }
  return tests;
}

// Mixed m with two through five prime factors. Also check all required prime powers.
function verify() {
  const tests=tables(), powers=[];
  for(let p=2;p<=97;++p){
    let d=2;
    while (d*d<=p && p%d) ++d;
    if(d*d<=p)continue;
    for(let v=1;v<=(p===2?16384:317);v*=p)powers.push({p,v});
  }
  let pure=0, last=0;
  for (const {p,v} of powers) {
    if(p*v===2 || p*v===7)continue;
    const witness=tests.find(({P,sign})=>
      sign[p===2?2:1]*P[v%P.length]*P[(p*v)%P.length]===-1);
    check(witness);
    pure++;
    last=Math.max(last,witness.q);
  }
  check(pure===powers.length-2);
  console.log("Pure orders checked, largest witness",pure,last);
  const stats=[[0,0,0],[0,0,0],[0,0,0],[0,0,0]];
  function test(a,b,c,d,e) {
    const p=a.p,q=b.p,r=c?c.p:1;
    if(!d && c && p===2 && q===3 && r===5 && a.v*b.v*c.v===1)return;
    const rec=stats[e?3:d?2:c?1:0];
    const largest=e?e.p:d?d.p:c?r:q, rest=e?p*q*r*d.p:d?p*q*r:c?p*q:p;
    let one=false, two=(largest-1)%rest!==0 && (largest+1)%rest!==0;
    if(!two)++rec[1];
    const v=a.v*b.v*(c?c.v:1)*(d?d.v:1)*(e?e.v:1);
    check(Number.isSafeInteger(v));
    for (let i=0;i<tests.length;i++) {
      const {q:l,sign,P}=tests[i], B=P.length;
      const k=v%B,x=k*p%B,y=k*q%B,z=x*q%B;
      let chi=P[k]*P[x]*P[y]*P[z];
      if(c && chi)chi*=P[k*r%B]*P[x*r%B]*P[y*r%B]*P[z*r%B];
      if(d && chi){
        const t=k*d.p%B, u=t*p%B, w=t*q%B, f=u*q%B;
        chi*=P[t]*P[u]*P[w]*P[f]*P[t*r%B]*P[u*r%B]*P[w*r%B]*P[f*r%B];
      }
      if(e && chi) {
        const t=k*e.p%B,u=t*p%B,w=t*q%B,f=u*q%B;
        const g=t*d.p%B,h=u*d.p%B,m=w*d.p%B,n=f*d.p%B;
        chi*=P[t]*P[u]*P[w]*P[f]*P[t*r%B]*P[u*r%B]*P[w*r%B]*P[f*r%B]*
             P[g]*P[h]*P[m]*P[n]*P[g*r%B]*P[h*r%B]*P[m*r%B]*P[n*r%B];
      }
      if(chi<0)one=true;
      if(chi*sign[largest%l]<0)two=true;
      if(one && two){ rec[2]=Math.max(rec[2],l); break; }
    }
    if(!one || !two)throw Error("Unresolved "+JSON.stringify([a,b,c,d,e]));
    ++rec[0];
  }
  for(let i=0;i<powers.length;i++){
    const a=powers[i];
    for(let j=i+1;j<powers.length;j++){
      const b=powers[j];
      if(a.p===b.p)continue;
      test(a,b,null);
      for(let k=j+1;k<powers.length;k++){
        const c=powers[k];
        if(c.p===b.p)continue;
        test(a,b,c);
        for(let t=k+1;t<powers.length;t++){
          const d=powers[t];
          if(c.p===d.p)continue;
          test(a,b,c,d);
          for(let u=t+1;u<powers.length;u++){
            const e=powers[u];
            if(d.p!==e.p)test(a,b,c,d,e);
          }
        }
      }
    }
  }
  console.log("Prime powers",powers.length);
  console.log("Mixed orders, second tests, largest witness prime");
  console.log("Pairs",...stats[0]);
  console.log("Triples",...stats[1]);
  console.log("Quadruples",...stats[2]);
  console.log("Quintuples",...stats[3]);
}
verify();
