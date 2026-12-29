# Two odd primes, one unbounded

**Proposed computer-assisted theorem.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$ and $P^2<4Q$. Set $U_0=0,\ U_1=1,\ U_{n+2}=PU_{n+1}-QU_n$. Let $p,q$ be distinct odd primes with

$$
 5\le p\le2000,\qquad q\not\equiv\pm1\pmod p.
$$

For all $a\ge2,\ c\ge1$, both $n=p^a q^c$ and $n=2p^a q^c$ have a prime away from $P^2-4Q$ dividing $U_n$ to odd exponent and no earlier positive-index term.

In particular this covers all 45,451 pairs $3\le q<p\le2000$ of odd primes with the larger prime repeated. For $p=5$ it covers **every** prime $q\equiv2,3\bmod5$. The previous [result with $q=3$](mixed-digits.md) also covers arbitrarily large $p\ge11$.

**Idea.** A counterexample needs one cutoff in a long list of signs. Vary the test multiplier in steps of $N/p$ to cancel complete blocks of $pq$ signs. Even $pq$ can be arbitrarily large. But the last block is a sum over integers with the multiples of $q$ subtracted, up to terms constant across tests. Each sum reduces to an endpoint modulo $p$. This replaces the size of $q$ by a residue.

![At p=17 and q=47 the first two tests miss the cutoff at 249 and the third rejects it](odd-pairs.svg)

For $N=17^2\cdot47$ and $k=249$, the endpoints are $249\bmod17=11$ and $\lfloor249/47\rfloor=5$. Varying the multiplier in steps of $799$ from bases 1 and 2 leaves the required bit constant in each test. Starting at 3 gives different bits already at the first two nonzero step residues. We do not assume that any sequence realizes this cutoff.

## 1. A family of necessary tests

Put $N=p^a q^c$, $D=N/p=pqW$ and $W=p^{a-2}q^{c-1}$. Assume failure. The [common sign equation (1)](half-step.md#1-the-common-input-for-both-two-prime-arguments) supplies $0\le k<N/2$. Write

$$
 b=k\bmod pq,\qquad B=b\bmod p,\qquad L=\lfloor b/q\rfloor,\qquad x=k/D.
$$

Here $L$ denotes an endpoint. The old-prime term in (1) will drop out. Choose a positive integer $T$ coprime to $pq$ and set $g=\lfloor Tx\rfloor$. Use

$$
 r=T+\ell D,\qquad 1\le\ell<2p,\quad p\nmid\ell,\quad T+\ell\text{ odd}.
$$

These are odd units, one for each nonzero step residue modulo $p$. They agree modulo $2q^c$ since their steps have the same parity. Thus (1) requires the following sum of three parts to be **constant in $\ell$**. Constants independent of $\ell$ can be dropped throughout.

**Frozen floor sum.** The actual summand is $\lfloor(\ell j+\lfloor Tj/D\rfloor)/p\rfloor$. First replace the inner floor by $g$. In a complete block of $pq$ positions each nonzero residue modulo $p$ occurs $q-1$ times among the units. Multiplication by $\ell$ permutes these residues. Thus the sum of remainders is fixed. The difference of the numerators summed over the block is even and division by the odd $p$ preserves that parity. Translating the last block to zero also costs a constant. Keep

$$
 A=\sum_{\substack{1\le j\le b\\(j,pq)=1}}\left\lfloor\frac{\ell j+g}{p}\right\rfloor.
$$

**Correcting the frozen sum.** For every $1\le i\le g$, undo one step on the positions $j<iD/T$. The floor changes exactly at $j\equiv-i/\ell\bmod p$, so omit $p\mid i$. A complete $pq$ block contributes $q-1$ such units, even. The correction bit is therefore

$$
 C=\sum_{\substack{1\le i\le g\\p\nmid i}}
 \#\{1\le j\le E_i:\ j\equiv-i/\ell\bmod p,\ q\nmid j\},\qquad
 E_i=\left\lfloor\frac{(iW\bmod T)pq}{T}\right\rfloor.
$$

Equality in $j\le iD/T$ is possible only when $T\mid i$ since $(D,T)=1$. In that case the endpoint is a multiple of $pq$ and excluded anyway.

**Reference bits.** The terms at $N/p$ and $N/(pq)$ are fixed. For $w=1,q$ set $v=N/w$ and $c_v=-v^{-1}\bmod T$, taking zero at $T=1$. Since $N\mid D^2$,

$$
 r^{-1}\equiv(1+c_v v)/T-\ell D(T^2)^{-1}\pmod v.
$$

After division by $v$, its fractional part is the residue below divided by $pT$, plus $1/(Tv)$. Since $v\ge p^2>2p$ this last term only decides ties. Keep

$$
 J=\sum_{w=1,q}\left[2\left((c_v p-T\ell w (T^2)^{-1})\bmod pT\right)\ge pT\right],
$$

where the last inverse need only be taken modulo $p$. The required constant is $A+C+J\bmod2$.

## 2. Why a finite residue search suffices

Remove multiples of $q$ from $A$. The remaining multiples of $p$ contribute a constant since $\ell$ has fixed parity. A full block of $p$ consecutive integers in the first sum costs a constant by the same remainder argument. The variable parts are

$$
 \sum_{j=1}^{B}\lfloor(\ell j+g)/p\rfloor+
 \sum_{j=1}^{L}\lfloor(q\ell j+g)/p\rfloor.
$$

Changing $q$ by a multiple of $p$ in the second sum changes only a constant since $\ell$ has fixed parity. In $C$, count all positions of residue $u=-i/\ell\bmod p$ up to $E_i$, then subtract those of residue $u/q\bmod p$ up to $\lfloor E_i/q\rfloor$. For $h_i=iW\bmod T$,

$$
 \lfloor E_i/q\rfloor=\lfloor h_i p/T\rfloor,\qquad
 E_i\bmod p=\lfloor (h_i q\bmod T)p/T\rfloor.
$$

Complete $p$ blocks in the first count add a constant. Finally $v=p^2(q/w)W$, so $J$ needs only $q\bmod pT$ and $W\bmod T$. Thus for fixed endpoints and $g$, constancy depends only on those residues.

We allow any unit $W\bmod T$ independently at each stage. For $q\ne3$ the last test has $T=3$. Given $s=q\bmod p$, the numbers $p+s,2p+s,3p+s$ realize every residue modulo 3. Retain those prime to 3. These substitutes need not be prime or odd. We use them only in the counting formulas, after dropping complete blocks for the actual odd prime. For a substitute $q'$ choose $b'=q'L+((B-q'L)\bmod p)$, which realizes both endpoints since $q'\ge p$. For $q=3$ use the actual endpoint constraint.

## 3. First two tests and reflections

Write $H(u)=[2(u\bmod p)>p]$ and take $t=2,4,\ldots,2p-2$. Divisions in $H$ are modulo $p$. Put $d=\lfloor x\rfloor$ and $g=\lfloor2x\rfloor$. Define

$$
 X(B,t)=\sum_{j=1}^B\lfloor(tj+d)/p\rfloor+H(t),
$$

$$
 Y(B,t)=\sum_{j=1}^B\lfloor(tj+g)/p\rfloor+H(t/4)
       +\sum_{\substack{1\le i\le g\\i\text{ odd}}} H(i/t).
$$

The tests at 1 and 2 respectively require $X(B,t)+X(L,qt)$ and $Y(B,t)+Y(L,qt)$ to be constant in $t$. For 1 the correction vanishes and both reference bits have been complemented. For 2 take $t$ the even lift of the odd $\ell$ modulo $p$. Changing the lift in the floor sums costs only a constant. Only odd $i$ contribute, with $i\le g<p$ and $E_i=\lfloor pq/2\rfloor$ since $W$ is odd. There are $(q-1)/2$ complete $p$ blocks plus the lower half of the residues. Removing multiples of $q$ subtracts a second lower-half count. Negating the two nonzero target residues gives the two upper-half bits.

For the reference at 2 let $u=r^{-1}\bmod v$. Then $2u\bmod v=1+(-\ell w/2\bmod p)D/w$. This residue is odd precisely when $2u>v$. As $D/w$ is odd, the bit is $H(tw/4)$, using that $(-2z\bmod p)$ is even precisely for $z$ in the upper half of the nonzero residues.

For either list $Z=X,Y$, replacing $B$ by $p-1-B$ gives $Z(B,-t)$ up to a constant. Subtract the last $B$ floors from the full sum, use $j\mapsto p-j$, and observe that every $H$ term flips under negation. Thus we may reflect **both** endpoints to arrange $L\le(p-1)/2$. We may also negate $q$ modulo $p$ by reflecting just $B$ and replacing $t$ by $-t$. This puts $s$ between 2 and $(p-1)/2$. Restore both symmetries before using any other test.

## 4. Exhaustion and reproduction

[residues.cpp](residues.cpp) enumerates primes $5\le p\le2000$, all $0\le d,L\le(p-1)/2$, all $0\le B<p$ and the stated $s$. It matches the two $X$ lists after subtracting each list's first bit. Up to 64 coordinates suffice for **rejection**. Every matching sample is followed by a full comparison. All entries in a hash bucket are retained. When increasing $d$ by one the only summand that flips for a given $t$ is at residue $-d/t$. In the second list the position $j$ can be replaced by $sj\bmod p$ since $t$ is even.

[pair_finish.py](pair_finish.py) tries $g=2d,2d+1$ with $g<p$, checks $Y$, then restores the reflections. Each surviving interval $[g/2,(g+1)/2)$ for $x$ is intersected with every overlapping $[i/T,(i+1)/T)$ using exact rational endpoints. A row survives if **some** permitted residues make the §1 sum constant. This relaxation can only add candidates.

| Stage | Remaining rows |
|---|---:|
| $T=1$, folded | [5,740](residue_rows.txt) |
| $T=2$, folded | 18, at $(p,s)=(5,2),(7,2),(7,3),(17,4)$ |
| Both reflections restored, duplicates removed | 60 |
| $q\ne3$, after $T=3$ | 0 |
| $q=3$, after $T=4$, then $T=7$ | 3, then 0 |

For $q=3$ the restored first two tests admit only $p=5,7$ with residue 3. Before $T=7$ only $p=5$ remains. Thus no necessary test is applied at a nonunit base. See the [log](pair_finish.txt). Run from this directory with C++17, Python 3.10+ and SymPy for the audit.

~~~sh
g++ -O3 -std=c++17 -fopenmp residues.cpp -o /tmp/lucas-residues
OMP_NUM_THREADS=3 /tmp/lucas-residues 2000 | diff - residue_rows.txt
python3 -B pair_finish.py | diff - pair_finish.txt
python3 -B audit_pairs.py | diff - audit_pairs.txt
~~~

The [audit](audit_pairs.py) recomputes the first pass without hashing through $p=47$, compares the general formula to original Jacobi symbols at ten levels and checks residue substitutions and the second test on samples. See [counts](audit_pairs.txt). These are cross-checks. The finite search is part of the proof and has no Lean certificate yet.

**Subsequent progress.** The [two-level test](compression.md) removes the unknown old-prime bit even for $q\equiv\pm1\bmod p$. It gives [all-exponent examples](products.md) in this range. The test can still be inconclusive.

**Where the argument stops.** If $q\equiv\pm1\bmod p$, the first two lists can match by symmetry alone. Even if $p^a\nmid q\pm1$ excludes the old prime $q$, those matches persist. If $p^a\mid q\pm1$ the local contribution from $q$ also needs attention. Squarefree indices lack $N\mid D^2$. The bound 2000 is a computation limit.

This draft addresses [Granville, §7](https://arxiv.org/abs/1212.6306) and awaits independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, implementation and writing.
