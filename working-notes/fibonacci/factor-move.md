---
title: "Moving a prime by pairing divisors"
subtitle: "A guide to the Lean proofs in Sections 4 and 5"
author: "Ian Doxsee · Research supplement for review"
geometry: margin=0.88in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. What the computation means

For a concrete example, take $k=105=5\cdot21$ and the pair $(1,30)$. Move the 5 from the second entry to the first. We want a multiple of 5 that remains 1 modulo 21. Take $85=5\cdot17$. Equation (4) of the [main draft](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/fibonacci/unrestricted.pdf) says that the two pairs $(1,30)$ and $(85,6)$ have the same bit. In both cases the product of the entries has gcd 15 with 105. This explains why their parity corrections agree. It takes a separate identity to prove that their bits agree.

Here is a proof using full residue sums throughout. For the standard sawtooth $A(x)$ use the fractional part minus $1/2$, with value zero at integers. Set
$$
 D_v(c,d)=v\sum_{i\bmod v}A(ci/v)A(di/v),\qquad
 X(z)=k\big(D_v(c,d)-D_v(c,2d)\big),\qquad v=k/z.
$$
Here $z$ runs through the squarefree products of the primes of $k$. Assume $k$ odd and $\gcd(c,d,k)=1$. We first prove that $X(z)$ is an integer and
$$
 X(z)\equiv e\left(\frac v{\gcd(v,cd)}\right)\pmod2,\qquad
 e(n)=[n\equiv3,5\bmod8].
$$

**Remove common factors.** If $p\mid v$ is prime and $p\nmid c$, sum over the $p$ lifts of each residue modulo $v/p$. Sawtooth distribution gives
$$
 D_v(c,pd)=pD_{v/p}(c,d).
$$
The same identity with the coordinates exchanged handles $p\mid c$ when $p\nmid d$. It applies to the doubled second entry as well, since $p$ is odd. At each step where a coordinate shares a prime with the level, strip one copy from that coordinate and from the level. The pair stays primitive, the scaled difference changes by an odd factor, and the reduced level $v/\gcd(v,cd)$ is unchanged.

**At a pair of units.** Permute the index by multiplication by $d$ and let $u=c/d\bmod v$. Pair opposite residues. At $1\le i\le(v-1)/2$ the difference $A(i/v)-A(2i/v)$ equals $-i/v$. Write $r_i$ for the least residue of $ui$. It is nonzero. The contribution of the pair is exactly
$$
 2kv\left(\frac{r_i}{v}-\frac12\right)\frac{-i}{v}
   =ki-2(k/v)r_i i\equiv i\pmod2 .
$$
The sum is integral with parity $(v^2-1)/8\bmod2=e(v)$. This also covers $v=1$ by the empty sum. The formal proof is in [LeafParity](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/lean/FirstPrimes/LeafParity.lean).

\newpage

# 2. The parity correction and the move

Assume $k$ has at least two distinct prime factors. Define
$$
 F(X)=\sum_z\mu(z)X(z),\qquad W(X)=\sum_z\mu(z)zX(z).
$$
In Lean the list of primes gives these sums by taking a difference at each prime. For instance the list $[p,q]$ gives $X(1)-X(p)-X(q)+X(pq)$ for $F$. Use the full list of distinct primes for the manuscript. The Lean statements also allow sublists under their divisibility and length hypotheses.

Let $R=k/\gcd(k,cd)$. The argument of $e$ above equals $R/\gcd(R,z)$, as both are the additive order of $zcd$ modulo $k$. Multiplication by a selected prime $p$ removes one $p$ from $R$ if present. It does not change the status of another prime. Because $e$ is additive modulo two on odd products, the parity of $X(z)$ is an affine function of the selection bits with increments $a_p=e(p)[p\mid R]$.

Both $F,W$ are even by cancellation. Their halves have the same parity for three or more primes. For exactly two primes $p,q$ the difference of their halves has parity
$$
 ((q-1)/2)a_p+((p-1)/2)a_q .
$$
Indeed $(z-1)/2$ is linear in the selection bits modulo two. Multiply by the affine parity of $X$ and sum over the cube. Every monomial missing a variable occurs an even number of times. Lean checks the equivalent congruence modulo four before dividing. The bits of $F/2,W/2$ are $j_k$ and $B_k\bmod2$ of the manuscript, since the extra multiplier $k$ is odd.

**Pair the divisors.** Now $k=pL$, $p$ prime, $p\nmid L$. Compare $X$ for $(c,pd)$ with $Y$ for $(pt,d)$, where $pt\equiv c\bmod L$, $p\nmid cd$, and the first pair is primitive. The second pair is primitive too. The two values of $R$ agree since $p$ is a unit modulo $L$.

For $z\mid L$ put $v=L/z$. The lift formula and simultaneous unit scaling give
$$
 \begin{aligned}
 D_{pv}(c,pd)&=pD_v(c,d)=pD_v(pt,d),\\
 D_{pv}(pt,d)&=pD_v(t,d)=pD_v(pt,pd)=pD_v(c,pd).
 \end{aligned}
$$
Apply these also with $2d$. Thus $X(z)=pY(pz)$ and $Y(z)=pX(pz)$. In the weighted sum the terms at $z,pz$ now exchange places with opposite signs. Consequently $W(X)=-W(Y)$. The corrections agree, so $F(X)/2$ and $F(Y)/2$ have the same parity. This proves (4) without converting the weighted sums into sums over units.

\newpage

# 3. Where the factor of three enters

Write $w_k$ for the bit of $W/2$. Suppose $3\nmid c$. When $3\nmid k$ the increments $a_p$ for $(c,1)$ and $(c,3)$ coincide. When $9\mid k$ they also coincide, since removing a single 3 still leaves the reduced level divisible by three. This explains the split between the two branches. We use $k$ here for the level where the correction is compared.

* **Adjoining three.** If $3\nmid k$, the array at level $3k$ for $(c,3)$ has entries $9X(z)$ at $z$ and $3Y(z)$ at $3z$, with $X,Y$ the level-$k$ arrays for $(c,1),(c,3)$. There is a factor 3 from the level, and another factor 3 from the full lift at the first entries. The alternating combination is $9F(X)-3F(Y)$. Divide by two and take parity. The two corrections cancel, giving
$$
 j_{3k}(c,3)=w_k(c,1)+w_k(c,3).
$$
* **Comparing adjacent levels.** For $9\mid k$, every supported $v=k/z$ is divisible by three. The array at level $k$ for $(c,3)$ is nine times the one for $(c,1)$ at $k/3$. Hence
$$
 j_k(c,1)+j_{k/3}(c,1)=w_k(c,1)+w_k(c,3).
$$
In the second case $k/3$ must still have at least two distinct primes. The proofs of these equalities and of (4) can be read as the last three theorems of [LeafParity](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/lean/FirstPrimes/LeafParity.lean). All three now concern the actual sums. Their hypotheses are arithmetic. The Lean definition uses a floor to obtain an integer array from a rational expression. The proof in Section 1 makes the floor exact on every divisor used.

# 4. What remains

[VanishingBridge](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/lean/FirstPrimes/VanishingBridge.lean) passes these boundary values to the final vanishing arguments, extending the bit by zero on nonprimitive pairs. It still assumes local laws, including the four-term relation, and reduction to representatives. A single move is verified. Iterating moves, including lifting representatives and reordering primes, remains to be connected. The identification of the weighted boundary with the interval sum and the deduction of its behavior from the sign lemma also remain on paper.

This supplement accompanies a proposed proof awaiting independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization and exposition.
