"use strict";
// Run with node explorations/six-squares/companions.js.
// The coordinate input is the previously checked distinct-square catalog.
const catalog = require("./levels.json");
function check(x) {
  if (!x) throw Error("verification failed");
}

function search(width, sizes) {
  const n = sizes.length;
  const mult = Array(n).fill(0), sky = Array(width).fill(0);
  const placed = sizes.map(() => []);
  let candidates = 0, nodes = 0, solutions = 0;
  function fill(H, area, first) {
    ++nodes;
    if (area === 0) {
      ++solutions;
      return;
    }
    const h = Math.min(...sky);
    // A second flat skyline would be an internal fault.
    let x = 0;
    if (!first) {
      while (x < width && (sky[x] !== h || sky[(x+width-1)%width] === h)) ++x;
      if (x === width) return;
    }
    for (let i = 0; i < n; ++i) {
      const s = sizes[i];
      if (h+s > H || sky[(x+s-1)%width] !== h) break;
      const k = placed[i].length;
      if (k === mult[i]) continue;
      if (mult[i] === 1 && 2*h+s !== H) continue;
      if (k === 0 && 2*h+s > H) continue;
      if (k === 1) {
        const [u, v] = placed[i][0];
        if (v+h+s !== H) continue;
        const d = Math.abs(x-u);
        if (h === v && (d === s || d+s === width)) continue;
        if (h === v+s && d === 0) continue;
      }
      placed[i].push([x,h]);
      for (let j = 0; j < s; ++j) sky[(x+j)%width] += s;
      fill(H,area-s*s,false);
      for (let j = 0; j < s; ++j) sky[(x+j)%width] -= s;
      placed[i].pop();
    }
  }

  function choose(i, area, max, parity) {
    if (i < n) {
      const s = sizes[i];
      for (let k = 0; k <= 2; ++k) {
        if (k === 1 && parity >= 0 && s%2 !== parity) continue;
        mult[i] = k;
        choose(i+1,area+k*s*s,k ? s : max,k === 1 ? s%2 : parity);
      }
      return;
    }
    if (!area || area%width) return;
    const H = area/width;
    if (max > H || (parity >= 0 && H%2 !== parity)) return;
    let bottom = 0;
    for (let j = 0; j < n; ++j) {
      const s = sizes[j];
      if (s === H) bottom += mult[j]*s;
      else if (mult[j] === 2) bottom += s;
    }
    if (bottom < width) return;
    ++candidates;
    fill(H,area,true);
  }
  choose(0,0,0,-1);
  console.log(width,candidates,nodes,solutions);
  check(!solutions);
}

const sets = new Map();
for (const [W,H,tiles] of catalog) {
  const size = tiles.map(t => t[0]).sort((a,b) => a-b);
  check(size.every(s => s < W && s <= 23));
  if (sets.has(W)) check(sets.get(W).join() === size.join());
  sets.set(W,size);
  // No nonidentity symmetry modulo W preserving the horizontal axis.
  let count = 0;
  for (const flipX of [false,true]) for (const flipY of [false,true])
    for (let t = 0; t < W; ++t)
      if (tiles.every(([s,x,y]) =>
        (flipX ? (2*x+s-t)%W === 0 : t === 0) && (!flipY || 2*y+s === H)))
        ++count;
  check(count === 1);
  for (const top of [false,true]) {
    const forbidden = new Set();
    for (const [s,x,y] of tiles)
      if (top ? y+s === H : y === 0) forbidden.add((2*x+s)%W);
    console.log(W,top ? "top" : "bottom",[...forbidden].sort((a,b)=>a-b).join());
  }
}
check(sets.size === 5 && catalog.length === 8);
for (const [W,used] of sets) {
  const complement = [];
  for (let s = 1; s <= 23; ++s) if (!used.includes(s)) complement.push(s);
  search(W,complement);
}
