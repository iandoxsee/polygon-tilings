"use strict";
// Exact checks for the strip thresholds. Run with Node.js 18 or newer.
const cover = [[0,5,33,35,60],[1,15,32,73,40,88],[2,50],[3,4],[6,7,65],[14],[13,8,11,10],[17,16],[18,64],[19],[9,59,26,43,24,29,22,56],[20,63,69,41,83,37,28],[12,45,21],[46],[31],[67],[52],[84],[57],[87],[30,38],[78,34],[74,75,76],[79],[61,81,42],[86],[39,53],[72],[55],[80],[70],[54],[47,51,85,77,23,25,68],[58],[82],[44,71,27],[36],[62],[66],[90],[48],[49],[89]];
const witness = [0,1,2,3,6,8,9,12,14,16,18,19,20,90,89,87,86,84,80,79,70,67,66,62,58,57,55,54,52,49,48,36,31,78,46,30,82,39,42,75,27,25,205,286,121,319,283,178,201,278,316,288,174,268,329,252,141,100,182,242,304,324,287,295,234,140,315,321,282,269,330,272,301,213,161,156,189,305,251,223,136,198,309,180,212,258,303,106,197,257,155,196,293,254,152,292,331,328,165,276,133,270,248,302,249,111,318,325,211,119,300,117,135,109,186,253,277,260,238,137,250,103,142,231,230,167,132];

function check(test) {
  if (!test) throw new Error("Certificate check failed");
}

// Fraction-free elimination on the graph Laplacian. The bottom height
// is zero. The upper height is initially one, then all heights are scaled
// to primitive integers. Check every intermediate product and quotient.
function profile(adj) {
  const n = adj.length;
  const A = adj.slice(1,-1).map((a,i) => Array.from({length:n-1}, (_,j) =>
    j === n-2 ? +a.includes(n-1) : i === j ? a.length : -a.includes(j+1)));
  let d = 1;
  for (let i=0; i<n-2; ++i) {
    const p = A[i][i];
    check(p > 0);
    for (let j=0; j<n-2; ++j) if (j !== i) {
      for (let t=0; t<n-1; ++t) if (t !== i) {
        const u = A[j][t]*p, v = A[i][t]*A[j][i];
        check(Number.isSafeInteger(u) && Number.isSafeInteger(v));
        check(Number.isSafeInteger(u-v) && (u-v)%d === 0);
        A[j][t] = (u-v)/d;
      }
      A[j][i] = 0;
    }
    d = p;
  }
  let Y = [0, ...A.map(a=>a[n-2]), d];
  if (Y.some((y,i) => i && y <= Y[i-1])) return;
  const gcd = (a,b) => b ? gcd(b,a%b) : a;
  const divisor = Y.reduce(gcd);
  Y = Y.map(y=>y/divisor);
  const T = [];
  for (let i=0; i<n; ++i)
    for (const j of adj[i])
      if (j>i) T.push([Y[j]-Y[i], Y[i]]);
  const W = adj[0].reduce((a,j)=>a+Y[j],0);
  if (new Set(T.map(t=>t[0])).size === T.length && T.every(t=>t[0]<W))
    return [W,Y[n-1],T];
}

// Enumerate k-edge graphs on increasing horizontal levels.
function profiles(k) {
  const results = [];
  for (let n=3; 3*n<=2*k+2; ++n) {
    const adj = Array.from({length:n},()=>[]), edges = [];
    for (let j=1; j<n; ++j)
      for (let i=0; i<j; ++i) edges.push([i,j]);
    function add(left,start) {
      if (edges.length-start < left) return;
      let need = 0;
      for (let i=0; i<n; ++i) {
        if (i>0 && (!left || i<edges[start][1]) && !adj[i].some(j=>j<i)) return;
        if (!left && i<n-1 && !adj[i].some(j=>j>i)) return;
        need += Math.max(0, (i===0 || i===n-1 ? 2 : 3) - adj[i].length);
      }
      if (need > 2*left) return;
      if (!left) {
        const P = profile(adj);
        if (P) results.push(P);
        return;
      }
      for (let p=start; p<=edges.length-left; ++p) {
        const [i,j] = edges[p];
        adj[i].push(j);
        adj[j].push(i);
        add(left-1,p+1);
        adj[i].pop();
        adj[j].pop();
      }
    }
    add(k,0);
  }
  return results;
}

// One realization suffices for a profile. Fill a lowest gap on the cylinder.
function place([W,H,T]) {
  const sky = Array(W).fill(0);
  function fill(unused,placed) {
    if (!unused.length) {
      check(sky.every(y=>y===H));
      return [W,H,placed.sort(([a],[b])=>a-b)];
    }
    const h = Math.min(...sky);
    const start = sky.findIndex((y,i)=>y===h && sky[(i+W-1)%W]>h);
    const stop = start>=0 ? start+1 : placed.length ? W : 1;
    for (const tile of unused) {
      const [s,y] = tile;
      if (y!==h) continue;
      for (let x=Math.max(0,start); x<stop; ++x) {
        const cells = Array.from({length:s},(_,i)=>(x+i)%W);
        if (!cells.every(i=>sky[i]===y)) continue;
        for (const i of cells) sky[i]+=s;
        const result = fill(unused.filter(t=>t!==tile), placed.concat([[s,x,y]]));
        if (result) return result;
        for (const i of cells) sky[i]-=s;
      }
    }
  }
  return fill(T,[]);
}

const table = new Map();
for (let k=1; k<=12; ++k) {
  const P = profiles(k);
  for (const p of P) {
    const key = [p[0],...p[2].map(t=>t[0]).sort((a,b)=>a-b)].join(",");
    if (!table.has(key)) {
      const r = place(p);
      if (r) table.set(key,r);
    }
  }
  console.log(k,P.length,table.size);
}
const R = [...table.values()];
const size = i => R[i][2].length;
function clash(i,j) {
  const [w,,t] = R[i], [W,,T] = R[j];
  return t.some(([s])=>T.some(([S])=>s*W===S*w));
}

// A part can supply at most one strip orbit. The best two parts
// containing 2 and 72 cannot both attain their individual bounds.
const ids = cover.flat().sort((a,b)=>a-b);
check(ids.length===91 && ids.every((v,i)=>v===i));
check(R.filter(r=>r[2].length<=11).length===91);
for (const part of cover)
  for (const i of part)
    for (const j of part) check(clash(i,j));
function bound(k) {
  return cover.reduce((v,part)=>v+Math.max(0,...part.map(i=>k-size(i))),0);
}
check(bound(10)===4 && bound(11)===17 && bound(12)===60);
for (const i of [2,72])
  check(cover.find(g=>g.includes(i)).every(j=>j===i || size(j)>size(i)));
check(clash(2,72));

// Verify coordinates without using the level graph or skyline.
let count = 0;
check(witness.length===127);
for (let m=1; m<=witness.length; ++m) {
  const i = witness[m-1], [W,H,T] = R[i];
  const cells = new Set();
  check(new Set(T.map(t=>t[0])).size===T.length);
  for (const [s,x,y] of T) {
    check(s>0 && s<W && x>=0 && x<W && y>=0 && y+s<=H);
    for (let a=0; a<s; ++a)
      for (let b=0; b<s; ++b) cells.add((x+a)%W+W*(y+b));
  }
  check(cells.size===W*H && T.reduce((z,[s])=>z+s*s,0)===W*H);
  check(witness.slice(0,m-1).every(j=>!clash(i,j)));
  count+=T.length;
  check(count===Math.max(9*m,10*m-4,11*m-17,12*m-59));
}
console.log("Verified all 127 thresholds through 128 offsets.",count,"sizes.");
