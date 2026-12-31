# How many index primes can the two norms see?

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively for the research, argument and exposition. The [Lean implications](TwinReturn.lean) with parameter zero handle the prime residue and multiplicity conclusions given the two factors, their residues and disjointness away from the index. The trace calculations below are written mathematics.

This note classifies the **modulo-eight test in [part B](twin-norm.md)**, including its failure. A prime already present in the squarefree part of the coefficient contributes to a character sum. Every additional prime in the index contributes an even factor. Once there are three distinct odd index primes, both norms have residue $1$ or $7$ modulo eight. That observation rules out this particular proof by reduction modulo eight, without ruling out the witness or other two-norm arguments.

## 1. Statement and use

Fix even nonzero $P$ and odd positive $Q=D u^2$ with $D$ squarefree, $u>0$ odd and $\gcd(P,Q)=1$. Assume the ratio of the two characteristic roots is not a root of unity and $\Delta=P^2-4Q\ne0$. There is no sign condition on $\Delta$. Let $m$ be odd with at least two distinct prime factors and $D\mid m$. Use $n=m$ for $D\equiv1\pmod4$, or $n=2m$ for $D\equiv3\pmod4$.

Take a primitive $m$th root $z$ and let $K=\mathbb Q(z+z^{-1})$, $d=\varphi(m)/2$. Put $\delta=1$ for $D\equiv1\pmod4$, $\delta=-1$ otherwise. Use the quadratic Gauss sum $g$ at conductor $D$ with root $z^{m/D}$ and character $\chi(a)=(a/D)$, the Jacobi symbol. When $D=1$ put $g=1$ and $\chi=1$. Thus $g^2=\delta D$, and
$$
 T=u g(z+\delta z^{-1})\in K,\qquad t_m=\mathrm{Tr}_{K/\mathbb Q}(1/T).
$$
The choice of the other radical changes the sign of $t_m$ and does not affect the test. All fractional congruences are in the rationals with odd denominator.

**Criterion.** Let $\eta=1$ if $Q\equiv3,5\pmod8$ and 0 otherwise. The two norms $N(T+P)$ and $N(T-P)$ are both $3$ or $5\pmod8$ exactly when
$$
 \eta\,\frac{\varphi(m)}4+\frac P2\,\frac{t_m}2\equiv1\pmod2. \tag{1}
$$
Then there is a prime $\ell\equiv3,5\pmod8$ outside $\Delta$ that first divides $U_j$ at $j=n$ and has odd valuation in $U_n$, where $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$. The possible improvement to two witnesses in [the two-norm criterion](twin-norm.md#1-a-criterion-independent-of-the-signs) still applies.

Write $\omega$ for the number of distinct prime factors. The trace satisfies
$$
  2^{\omega(m)-1}\mid t_m. \tag{2}
$$
Consequently (1) **never passes for $\omega(m)\ge3$**. For $\omega(m)=2$ the answer depends only on the prime support and the coefficients, with arbitrary positive exponents. The formulas below give a finite computation at conductor $D$ even if the exponents are very large.

For example take $P\equiv2\pmod4$, $Q=pr u^2\equiv3\pmod8$, $p\equiv3\pmod4$, $r\equiv1\pmod4$ distinct primes and $(r/p)=-1$. Then the test passes at **every $n=2p^a r^b$ with $a,b\ge1$**. This includes $Q=35$ with $p=7,r=5$, for example $(P,Q)=(2,35)$ with nonreal roots and $(18,35)$ with real roots. This example is proved in §5.

![Adding a third prime kills the trace correction for Q equal to 35.](trace-depth.svg)

## 2. Recover the exact test

The norm splitting and coprimality argument of [the two-norm note, §§1–2](twin-norm.md) uses only the sign choice above, $D\mid m$, even $d$, and the largest prime of $m$ being at least 5. In particular it works for any number of distinct prime factors of $m$ from two onward. The product of the norms is the last cyclotomic factor $C_n$. As $\Phi_n(-1)=1$, squaring $N(T)$ gives $Q^d$ and hence $N(T)=\pm Q^{d/2}$ is odd. The coefficients of the polynomial with roots the conjugates of $1/T$ have odd denominators.

Let $e_2$ denote the second elementary symmetric sum of these roots. As in [§4 there](twin-norm.md#4-the-second-residue-calculation),
$$
 t_m^2-2e_2=\mathrm{Tr}(1/T^2)
 =\begin{cases} J_2(m)/(8Q)&\delta=1,\\ J_2(m)/(24Q)&\delta=-1,\end{cases}
 \qquad J_2(m)=\prod_{p^a\parallel m}p^{2a-2}(p^2-1).
$$
The derivation by summing over roots and Möbius inversion has no restriction on the number of prime factors. Since $64\mid J_2(m)$, (2) implies that $e_2$ is even. Hence
$$
 N(T\pm P)\equiv N(T)(1\pm P t_m)\pmod8.
$$
Modulo eight up to sign, the two classes are represented by 1 and 5, and multiplying by 5 interchanges them. The residue of $N(T)$ up to sign is $5^{\eta d/2}$. The second factor has residue $5^{(P/2)(t_m/2)}$. This proves (1) once we have (2). If $\omega(m)\ge3$ then $8\mid\varphi(m)$, giving the claimed limitation.

## 3. Adding primes and exponents

Set $k=m/D$. Write $\epsilon(j)=(-1)^{(j-1)/2}$ for odd $j$ when $\delta=1$, and $\epsilon(j)=1$ when $\delta=-1$. Then
$$
 t_m=k\epsilon(k)\prod_{l\mid m,\ l\nmid D}
 \left(1-\frac{\chi(l)}{l\epsilon(l)}\right)t_D, \tag{3}
$$
where the product is over primes. For $D>1$, $t_D$ uses the root $z^k$ and the same $g,u$. For $D=1$, use the formal value $t_1=1/(4u)$, half the single summand on the full group at level 1.

Here are the details. For odd $j$,
$$
 \sum_{x^j=y}\frac1{x+\delta x^{-1}}=\frac{j\epsilon(j)}{y+\delta y^{-1}}.
$$
This follows from $x/(x^2+\delta)=\tfrac12((x-c)^{-1}+(x+c)^{-1})$ for $c^2=-\delta$, and the logarithmic derivative of $X^j-y$ at $\pm c$. The denominators are nonzero for the roots used here.

Twice the trace is the sum over all units $a$ modulo $m$ of $\chi(a)/(ug(z^a+\delta z^{-a}))$. Sum first over all residues coprime to $D$, then use inclusion-exclusion to remove the other primes. For a squarefree product $b$ of removed primes, the terms with $b\mid a$ have $a=bh$ and weight $\chi(b)\chi(h)$. For each fixed unit $h$ modulo $D$ their arguments run through all $(k/b)$th roots of $(z^k)^h$. The preceding identity gives multiplier $\chi(b)(k/b)\epsilon(k/b)$. Summing with coefficient $\mu(b)$ proves (3).

For $D=1$ every factor in this product is divisible by four, since $l\epsilon(l)\equiv1\pmod4$. This gives $v_2(t_m)\ge 2\omega(m)-2$. For $D>1$ each additional prime contributes at least one factor of two. It remains to prove $2^{\omega(D)-1}\mid t_D$. Formula (3) also shows directly that raising existing exponents multiplies $t_m$ by an odd integer, which preserves the bit in (1).

## 4. A character sum at the coefficient conductor

For a character $\psi$ modulo $f$ put
$$
 B_f(\psi)=\frac1f\sum_{1\le a\le f,\ (a,f)=1}a\psi(a).
$$
Let $\chi_4$ be the nontrivial character modulo four. For $D>1$ one has
$$
 t_D=\begin{cases}
 (1-\chi(2))B_D(\chi)/(2u)&D\equiv3\pmod4,\\
 -B_{4D}(\chi_4\chi)/(2u)& D\equiv1\pmod4.
 \end{cases} \tag{4}
$$

Indeed for $w=z^k$, the Gauss identity $\sum_a\chi(a)w^{aj}=\chi(j)g$ holds by a change of variables for unit $j$, and by cancellation at a prime dividing $\gcd(j,D)$ otherwise. In the minus case use
$$
 \frac{1}{x-x^{-1}}=\frac1{x-1}-\frac1{x^2-1},\qquad
 \frac1{x-1}=\frac1D\sum_{j=0}^{D-1}j x^j
$$
for $x^D=1$, $x\ne1$. Applying the Gauss identity in the full trace and halving gives the first row. In the plus case use
$$
 \frac1{x+x^{-1}}=\frac12\sum_{j=0}^{D-1}(-1)^j x^{2j+1}.
$$
The resulting trace is $\sum_{j=0}^{D-1}(-1)^j\chi(2j+1)/(4u)$. Pairing $a$ and $a+2D$ in $B_{4D}(\chi_4\chi)$ gives the second row.

**Divisibility without class numbers.** For any nontrivial character $\psi$ modulo $f$ and prime $l\nmid f$, its induced character at $fl$ satisfies
$$
 B_{fl}(\psi)=(1-\psi(l))B_f(\psi).
$$
Sum over all lifts and remove multiples of $l$. The constant lift term vanishes since $\sum_a\psi(a)=0$.

Let $h=\omega(D)$, and write $\chi_i$ for the Legendre characters at its $h$ primes. We claim
$$
 2^{h-1}\mid B_D(\chi),\qquad 2^h\mid B_{4D}(\chi_4\chi)
 \quad (h\ge1).
$$
For the first claim expand $\prod_i(1-\chi_i)$ in the weighted sum defining $B_D$, restricting to units. Its total is divisible by $2^h$ since $D$ is odd. The empty subset contributes $\varphi(D)/2$. Each proper nonempty subset contributes a multiple of $2^{h-1}$ by induction on $h$ and the induced-character identity. This gives the claim for the full subset, including the base case $h=1$.

For the second claim perform the same expansion with $\chi_4\prod_i(1-\chi_i)$ at $4D$. Each proper nonempty subset contributes a multiple of $2^h$ by induction. Pairing $a$ with $a+2D$, the entire weighted sum equals
$$
 -2^{h-1}\sum_{0<a<2D,\ (a,2D)=1,\ \chi_i(a)=-1\ \forall i}\chi_4(a).
$$
After division by $2^{h-1}$ its parity is the parity of the number of terms, $\varphi(D)/2^h$ by the Chinese remainder theorem. This is odd exactly when all primes of $D$ are 3 modulo four. The empty subset contributes
$$
 B_4(\chi_4)\prod_{l\mid D}(1-\chi_4(l))=-\tfrac12\prod_{l\mid D}(1-\chi_4(l)).
$$
After division by $2^{h-1}$ it has exactly the same parity. The two contributions cancel modulo $2^h$, proving the induction. This cancellation is necessary because of the denominator four. Equations (3) and (4) now prove (2).

## 5. A coefficient with two different odd primes

Take $D=pr\equiv3\pmod8$ with $p\equiv3$ and $r\equiv1\pmod4$, and $\chi_p(r)=-1$. In the first expansion above with $h=2$, the empty term $\varphi(D)/2$ is divisible by four. The character $\chi_r$ is even and nontrivial, hence $B_r(\chi_r)=0$ by reflection. The remaining singleton contributes $2B_p(\chi_p)$, twice an odd rational with odd denominator by the same expansion at $p$. Therefore $B_D(\chi)\equiv2\pmod4$. Since $\chi(2)=-1$, we get $t_D\equiv2\pmod4$ and likewise for $t_m$ by (3). The first term in (1) is even because $4\mid r-1$. Thus (1) passes for $P\equiv2\pmod4$ as asserted.

The test constrains residues, not the actual square classes of the norms. A failed test does not imply a failed Lucas index. In particular, the obstruction for three or more odd primes concerns only these two specific norms and reduction modulo eight.
