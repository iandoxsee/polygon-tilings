"use strict";
// Run with node explorations/fifty-nine.js. See fifty-nine.md for the geometry.
function check(x) {
  if (!x) throw Error("unexpected case");
}

const sides = [];
for (let i=1; i<=16; ++i) for (let j=1; j<=10; ++j) {
  const k=(80-5*i-8*j)/7;
  if (k>=0 && Number.isInteger(k)) sides.push([i,j,k]);
}
const options = [];
for (const a of sides) for (const b of sides) for (const c of sides) {
  if (a[0]>b[0] || b[0]>c[0]) continue;
  const [I,J,K]=a.map((v,i)=>v+b[i]+c[i]);
  const x=26-I, y=26-J;
  const minimum=38+Math.ceil(Math.max(10*x+9*y,2*x+13*y)/7);
  if (minimum<=60) options.push([a,b,c,minimum,(I+J+K)%2]);
}
check(JSON.stringify(options)===JSON.stringify([
  [[5,6,1],[8,5,0],[8,5,0],58,0],
  [[8,5,0],[8,5,0],[8,5,0],59,1]
]));

const odd=[], even=[];
for (let x=-7; x<=7; ++x) for (let y=-7; y<=7; ++y) {
  const z=(5*x+8*y)/7;
  if (!Number.isInteger(z) || (!x && !y)) continue;
  const s=Math.abs(x)+Math.abs(y)+Math.abs(z)-2;
  check(7*s>=Math.max(10*x+9*y,2*x+13*y));
  if (7*s===10*x+9*y) odd.push([x,y,z,s]);
  if (7*s===2*x+13*y) even.push([x,y,z,s]);
}
check(JSON.stringify(odd)===JSON.stringify([[1,2,3,4],[3,-1,1,3],[4,1,4,7],[7,0,5,10]]));
check(JSON.stringify(even)===JSON.stringify([[-2,3,2,5],[-1,5,5,9],[0,7,8,13],[1,2,3,4]]));
function totals(list,X,Y,Z,S) {
  const answers=[];
  function visit(i,x,y,z,s,tiles) {
    if (i===list.length) {
      if (x===X && y===Y && z===Z && s===S) answers.push(tiles);
      return;
    }
    const [a,b,c,d]=list[i];
    for (let k=0; s+k*d<=S; ++k)
      visit(i+1,x+k*a,y+k*b,z+k*c,s+k*d,tiles+k*c*c);
  }
  visit(0,0,0,0,0,0);
  return answers.sort((a,b)=>a-b);
}
const first=totals(odd,14,14,26,38), second=totals(even,2,11,14,21);
check(first.join()==="74,80,86,88");
check(second.join()==="40,52,82");
console.log("Boundary cases", JSON.stringify(options));
console.log("Patch totals before the final geometric exclusion", first, second);
