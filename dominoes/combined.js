"use strict";
// Run with node dominoes/combined.js. No packages required.
// Each entry lists an extension multiplier and its auxiliary primes.
const trials = [
  [1,[11,13,19,31,59,71,83,113,139,241,251,281,337,419,601,2281,3361,4481,5521,5881,6299,37633,70139,75937]],
  [11,[23,43,89,109,131,307,353,461,463,617,659,881,1187,1321,2113,2309,2311,3697,4159,5741,7393,9241,11483,11549,16633,18481,23099,23869,41117,41579,55441,74051]],
  [13,[79,181,313,389,521,599,911,1091,1249,1949,2339,3121,3821,6007,7643,14923,15991,21841,22229,22307,26209,29641,33461,54601,59149,62791,63337,66923,76441,151787,197651]],
  [17,[67,101,103,137,409,509,953,1019,1361,1427,2857,3229,8161,8297,9521,10709,14281,15607,25841,33931,45697,55217,65789,87721,264179]],
  [19,[37,191,227,379,457,683,761,797,1217,1709,2129,2281,2659,3989,4561,9043,9311,13681,14593,19379,19457,19949,20521,21013,34961,42179,63841,179057,179549]],
  [23,[47,229,643,827,967,1151,1289,1931,3313,4831,5521,7591,17387,26497,28979,67619,96601,206081,225629,284833]],
  [29,[173,233,347,811,2029,2089,5569,6961,8527,8699,9281,11369,13921,18097,20357,22619,26449,30161,41411,41761,53939,60899,90481,136417,226201,231419,259841]],
  [31,[61,311,619,1301,1303,1489,4339,5021,5209,8681,16927,19219,19841,26041,29761,34721,50593,52081,65099,84629,156241,192571]],
  [37,[223,443,593,739,1109,1481,1777,2591,4441,4663,5179,6217,12433,26641,31081,32561,37223,50321,78737,86579,93241,104119,129499,236209,295259,299699]],
  [41,[163,491,1229,1231,2297,2459,9103,16073,22961,24107,47149,49201,51659,54121,60271,68881,94709,102337,120539,148091,275521,289297]],
];

function check(condition) {
  if (!condition) throw Error("verification failed");
}
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

// A set bit encodes a nonsquare. Only entries at units are used.
function signs(N, primes) {
  check(primes.length <= 32);
  const S = new Uint32Array(N);
  for (let j = 0; j < primes.length; ++j) {
    const q = primes[j];
    check(q > 2 && q < 1000000);
    for (let i = 2; i*i <= q; ++i) check(q % i !== 0);
    const square = new Uint8Array(q);
    for (let i = 1; i < q; ++i) square[(i*i) % q] = 1;
    let a = 0, b = 1;
    for (let i = 0; i < N; ++i) {
      if (!a) check(gcd(i,N) !== 1);
      if (!square[a]) S[i] |= 1 << j;
      const c = (a + 2*b) % q;
      a = b;
      b = c;
    }
    // Shifting by N multiplies every Pell value by the square b.
    check(a === 0 && square[b]);
  }
  return S;
}

const B = 840;
const U = [];
for (let x = 1; x < B/2; ++x) if (gcd(x,B) === 1) U.push(x);
check(U.length === 96);
const base = signs(B, trials[0][1]);
const pairs = [];
// Both signs of each input have identical characters at odd indices.
// Interchanging p and f also leaves the square test unchanged.
for (const p of U) for (const f of U) {
  if (p > f) continue;
  const witnesses = [];
  for (const u of U) {
    if ((base[u] ^ base[p*u%B] ^ base[f*u%B] ^ base[p*f*u%B]) === 0)
      witnesses.push(u);
  }
  if (witnesses.length)
    pairs.push({p, f, witnesses, weight: p === f ? 1n : 2n});
}
let period = BigInt(B), total = BigInt(U.length * U.length);
function count() {
  return pairs.reduce((n,pair) => n + pair.weight, 0n);
}
check(count() === 426n);
function lifts(u, N) {
  const result = [];
  for (let i = u; i < N; i += B)
    if (gcd(i,N) === 1) result.push(i);
  return result;
}

// Tabulate all possible witnesses for one lifted f at a time.
// The witness may be different for each extension.
function surviving(pair, N, S) {
  const P = lifts(pair.p,N), F = lifts(pair.f,N);
  const V = pair.witnesses.flatMap(v => lifts(v,N));
  let hits = 0;
  const diff = new Int32Array(N);
  for (const f of F) {
    for (const v of pair.witnesses) {
      for (let x = v; x < N; x += B) diff[x] = S[x] ^ S[f*x%N];
      for (let y = pair.p*v%B; y < N; y += B) diff[y] = S[y] ^ S[f*y%N];
    }
    for (const p of P) {
      for (let j = 0; j < V.length; ++j) {
        const u = V[j];
        if (diff[u] === diff[p*u%N]) {
          ++hits;
          break;
        }
      }
    }
  }
  return BigInt(hits);
}

for (const [k, list] of trials.slice(1)) {
  check(gcd(Number(period % BigInt(k)),k) === 1);
  period *= BigInt(k);
  const N = B*k, S = signs(N,list);
  const units = lifts(1,N).length;
  total *= BigInt(units*units);
  for (const pair of pairs) pair.weight *= surviving(pair,N,S);
  console.log(k, String(count()), String(total));
}
check(count() === 4003375577436160n);
check(total === 7795049038141659807744000000n);
check(count()*10n**12n < total);
