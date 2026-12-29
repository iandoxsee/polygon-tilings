# Pairing the two halves of a block

**Proposed theorem.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$ and $P^2<4Q$. In $U_0=0,\ U_1=1,\ U_{n+2}=PU_{n+1}-QU_n$, a witness at $n$ is a prime away from $P^2-4Q$ that first divides the sequence at positive index $n$ and occurs there to odd exponent. There is a witness at every

$$
 n=2^c p^a,\qquad p\text{ an odd prime},\quad a,c\ge2.
$$

**Why pair the tests?** The [earlier test](mixed-digits.md#4-why-the-same-test-cannot-settle-powers-of-two-times-odd-prime-powers) admits a spurious cutoff for every $p\ge5$. For example take $N=484$ and $k=227$. The old offset is $\lfloor227/44\rfloor=5$ and $227\bmod22=7$. The paired test will use $\lfloor227/22\rfloor=10$. Trying more multipliers from that same family cannot help. Shift each multiplier by half the modulus. On the odd positions that survive in the sum, a floor and its shifted partner combine into one floor with twice the slope. Now two different offsets must work for the same cutoff.

![For p=11 the two tests use the same odd positions but offsets d and floor of d divided by two](half-step.svg)

## 1. The common input for both two-prime arguments

Write $N=p^a q^c$ with $p$ odd prime, $a\ge2$. Here $q=2,c\ge2$. For the [odd-prime argument](odd-pairs.md) take a different odd prime $q$, $c\ge1$, $q\not\equiv\pm1\bmod p$. Take $n=N$, also allowing $n=2N$ if $N$ is odd. Use least nonnegative residues. All sign equations are modulo two.

If no witness exists, **one** integer $0\le k<N/2$ works for every positive odd $r$ prime to $N$ in

$$
 \sum_{\substack{1\le j\le k\\(j,N)=1}}\left\lfloor\frac{rj}{N}\right\rfloor
 +\sum_{w\mid pq} H_{N/w}(r)=L(r),\qquad
 H_v(r)=[2(r^{-1}\bmod v)>v]. \tag{1}
$$

Here $L$ depends only on $r\bmod 2q^c$, $L(1)=0$, and $L=0$ if $q^c$ divides neither $p-1$ nor $p+1$.

This uses the **proof** of the [comparison lemma](comparison.md), whose original size hypothesis need not hold. In §1 there the prime 2 cannot divide the norm since $Q$ is even. An odd index prime $q\ne p$ in the norm would require $p^a\mid q\pm1$ by the reduced order, excluded here. At $p$ that order must be divisible by $q^c$. The argument away from the index, the reference and the local symbols in §§1–3 are unchanged. At the possible place over $p$ the reduced $N$th root has order $q^c$, giving the stated dependence of $L$. For a suffix the full bit is zero by §4 because the two odd prime powers have unit groups of even order. Finally the four Möbius terms in $\Phi_N(2)$ have exponents $N/w\ge3$. Thus 2 has Jacobi symbol $+1$ for every denominator $2^{N/w}-1$. Multiplicativity and the [Lenstra–Granville formula](seven.md#an-existing-inverse-formula) give exactly (1).

## 2. One full block costs a constant

Return to $q=2$. Choose $m$ with prime divisors precisely $2,p$ and $m^2\mid N$. Put $A=N/m$, $r=1+\ell A$. Since $N\mid A^2$, the inverse is $1-\ell A$. In particular

$$
 H_{N/w}(r)=[0<2(w\ell\bmod m)\le m],\qquad
 \lfloor rj/N\rfloor=\left\lfloor\frac{\ell j+\lfloor j/A\rfloor}{m}\right\rfloor.
$$

For the first formula, divide the inverse by $N/w$ and reduce modulo one. The small positive $w/N$ puts equality at the midpoint in the upper half. Every nonzero distance from the midpoint is at least $1/m$ since $m$ is even and $w/N\le1/m$.

In a complete block of length $m$, the offset $\lfloor j/A\rfloor$ is fixed on its unit positions because $m\mid A$. Compare multipliers $\ell$ with the same gcd with $m$ and the same parity. The residues of $\ell j$ on these positions form the same multiset by the unit action. The difference of the floor sums is therefore the difference of the multipliers times the sum of the positions divided by $m$. In block number $i$ starting with zero, this last quotient is $(2i+1)\varphi(m)/2$ by pairing opposite units. The difference is even. Also translating the final partial block back to zero changes the sum by a constant modulo two within each family.

Thus only $b=k\bmod m$ and $d=\lfloor k/A\rfloor<m/2$ matter for differences. If the endpoint is a block boundary then $b=0$ and the partial sum is empty.

## 3. A second offset

Set $m=2p$. Take $t$ through the even lifts $2,4,\ldots,2p-2$, and use the two families $\ell=2t$ and $\ell=2t+p$. Each separately fixes the gcd and $\ell\bmod4$, hence $L$ since $2^{c+1}\mid4A$. In each family the bits for $w=p,2p$ are constant. At $\ell=2t$ the other two bits sum to

$$
 R(t)=[2(t\bmod p)>p]+[2(2t\bmod p)>p].
$$

Indeed each original bit is the complement of the corresponding displayed bit. Shifting by $p$ flips just the $w=1$ bit. Write $e=\lfloor d/2\rfloor$. For odd $j$,

$$
 \left\lfloor\frac{2tj+d}{2p}\right\rfloor=\left\lfloor\frac{tj+e}{p}\right\rfloor,\qquad
 \left\lfloor\frac{2tj+d}{2p}\right\rfloor+
 \left\lfloor\frac{(2t+p)j+d}{2p}\right\rfloor
 =\left\lfloor\frac{2tj+d}{p}\right\rfloor+\frac{j-1}{2}.
$$

Keep the first test and add the two tests. In the sum, $2t$ runs through the even lifts modulo $2p$ again. We may assume $b\le p-1$. Indeed if $b\ge p$, subtract the tail from a full block in both resulting sums and replace $j$ by $2p-j$. This replaces $b$ by $2p-1-b$ and $t$ by $-t$. Full blocks cost constants, and $R(-t)=R(t)$.

With $B=\lfloor(b+1)/2\rfloor$ there must now be two bits $z,w$ such that for every even lift $t$,

$$
 F_d(t)=z,\qquad F_e(t)+R(t)=w,\qquad
 F_u(t)=\sum_{j=1,3,\ldots,2B-1}\left\lfloor\frac{tj+u}{p}\right\rfloor. \tag{2}
$$

## 4. Six tests for every prime at least 11

At residues $-1,1,-2,2$ we have $R=0$. Put $O(x)=\min(B,\lfloor(x+1)/2\rfloor)$, counting odd positions up to $x$. In the next display division inside $O$ rounds down. At those four residues, in order, $F_u$ takes the bits

$$
 O(u),\quad O(p-1-u),\quad O(u/2)+O((p+u)/2),\quad
 O((p-1-u)/2)+O((2p-1-u)/2). \tag{3}
$$

Use the lifts $p-1,p+1,-2,2$, adding $2p$ if needed. The first two floors start with the odd summand $j$. For $-2$ count crossings of $2j>u$ and $2j>p+u$, and for $2$ count $2j\ge p-u$ and $2j\ge2p-u$. Taking complements twice leaves the parity unchanged.

**These four tests force $z=w$.** Suppose they differ. Then $O(p-1-d)$ and $O(e)$ are strictly below $B$, since $O(p-1-e)$ and $O(d)$ respectively have larger or equal arguments and opposite parity. Put $U(x)=\lfloor(x+1)/2\rfloor\bmod2$. Thus $z=U(p-1-d)$ and $w=U(e)$. Entries three and four at $d$ force

$$
 O((p+d)/2)\equiv1,\qquad U((p-1-d)/2)=1,
$$

using $\lfloor(2p-1-d)/2\rfloor=p-1-e$. For each remaining count independently allow either $U(x)$ or $B\bmod2$. This enlarges the possibilities. Since $U$ has period four, try $p=17,19,21,23$ and $d=0,\ldots,15$ as representatives modulo 8 and 16. Retaining the two conditions just displayed, $z\ne w$, $O(d)\equiv z$ and $O(p-1-e)\equiv w$ leaves the following rows, all with $z=0,w=1$. The last columns give an entry of (3) at $e$ that cannot equal $w$.

| $p\bmod8$ | $d\bmod16$ | even $B$ | odd $B$ |
|---|---|---|---|
| 1 | 4 | 4 | 3 |
| 1 | 12 | 3 | 4 |
| 7 | 3 | 3 | 4 |
| 7 | 11 | 4 | 3 |

**The two half residues force $z\ne w$.** Choose $C=\pm1$ so $t_0=(1+Cp)/2$ is even. Both $R(t_0)$ and $R(-t_0)$ are one. For $2u\ge p$ use $t_0$. Since $p<j+2u<3p$, each floor is $\lfloor Cj/2\rfloor+1$. For $2u<p$ use $-t_0$. Since $-p<2u-j<p$, each floor is $\lfloor-Cj/2\rfloor$, of the same parity as before because $j$ is odd. The chosen values of $F_d$ and $F_e$ therefore agree. Equation (2) gives opposite constants, a contradiction.

## 5. Small primes and verification

[dyadic.py](dyadic.py) checks §2 directly for every $b,d$ with $0\le b<m$ and $0\le d<m/2$, comparing $\ell=0,\ldots,2m-1$ within classes of fixed gcd and fixed residue modulo the indicated period.

| Prime | Condition | $m$ | Period | Reason |
|---|---|---|---|---|
| 5 | all | 10 | 4 | $2^{c+1}\mid4A$ |
| 3, 7 | $c\ge4$ | $4p$ | 2 | $2^c>p+1$, so $L=0$ |
| 3, 7 | $a\ge4$ | $2p^2$ | 4 | $2^{c+1}\mid4A$ |

For $p=3,7$ and $a,c\in\{2,3\}$ the program checks (1) directly for each $k$, allowing any function $L$ with the stated period and $L(1)=0$. All eight cases fail by $r=53$. See the [output](dyadic.txt).

[HalfStep.lean](HalfStep.lean) checks the paired floor identities, the residue obstruction and its implication $z=w$ given the four counts at each offset. See the [axioms](half-lean.txt). The passage to (2), derivation of (3), half residues and small-prime verification remain outside Lean. The [audit](audit_pairs.py) checks examples against actual Jacobi symbols and tests the six formulas through $p=100$.

~~~sh
python3 -B dyadic.py | diff - dyadic.txt
python3 -B audit_pairs.py | diff - audit_pairs.txt  # requires SymPy
cd ../../lean
lake env lean ../lucas-frontier/sieve/HalfStep.lean | diff - ../lucas-frontier/sieve/half-lean.txt
~~~

This draft addresses [Granville, §7](https://arxiv.org/abs/1212.6306) and awaits independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, implementation and writing.
