# A sign deficiency bound from the arithmetic of q−1

**Proof draft for independent review.** Let $q$ be an odd prime and $G=(\mathbb Z/q)^\times/\{\pm1\}$. Let $C_q$ be the binary span of the signs $S_r(x)=\lfloor rx/q\rfloor+\lfloor x/q\rfloor\bmod2$ and their multiplicative translates for positive odd $r$ prime to $q$, as in [the prime-level criterion](windows.md). Put $\delta_q=|G|-\dim C_q$.

**Criterion.** Suppose
$$
 (q-1)/2=hP,\qquad P\text{ an odd prime},\quad (h,P)=1,
$$
and write $h_o$ for the odd part of $h$, $d=\varphi(2h)$. Assume
$$
 \operatorname{ord}_P(2)=P-1,\qquad
 (\operatorname{ord}_{h_o}(2),P-1)=1,\qquad
 q>(2h/\sqrt d)^d. \tag{1}
$$
Use order one at modulus one. Then
$$
 \delta_q\le h-h/h_o.
$$
In particular the signs have full rank if $h$ is a power of two. This decision uses multiplicative orders and the cofactor alone, with no signature calculations. The hypotheses are restrictive. We do not assert infinitely many primes satisfy them.

**Idea.** Frobenius can change a nontrivial order-$P$ character arbitrarily while keeping its cofactor component fixed. A missing character of this kind would make a sum over just $h$ positions invariant under the subgroup of order $P$. On doubling the argument, this sum would then transform by a scalar and a constant. The additive Fourier transform turns this into an impossible identity of rational functions. A norm estimate, as in [the tower bound](rank.md), guarantees no exponents collide.

![Observed and bounded deficiencies by cofactor](upper.svg)

## 1. What a missing character would imply

Work over the algebraic closure of $\mathbb F_2$. Write $G=H\times L$ with $|H|=h$, $|L|=P$. Suppose a character $\chi=\theta\psi$, with factors on $H,L$ and $\psi$ nontrivial, satisfies
$$
 \sum_{x\in G}\chi(x)S_r(x)=0\qquad\text{for all }r.
$$
By taking powers of two, the same holds with $\psi$ replaced by any nontrivial character of $L$, retaining $\theta$. Indeed the order of $\theta$ divides $h_o$, so powers of Frobenius at multiples of $\operatorname{ord}_{h_o}(2)$ fix $\theta$ and permute these characters transitively by (1). Fourier inversion on the odd-order group $L$ therefore shows that
$$
 \sum_{u\in H}\theta(u)S_r(ux)
$$
is constant in $x\in L$. Replacing $x$ by $vx$ for fixed $v\in H$ scales it by $\theta(v)^{-1}$.

Let $f(x)$ be the parity of the least nonnegative integer representative of $x\bmod q$. Then $S_r(x)=f(rx)+f(x)$ for odd lifts of $r$. Choose representatives of $H$ in the subgroup of order $2h$ modulo $q$, and form
$$
 F(x)=\sum_{u\in H}\theta(u)f(ux)
$$
on all residues, with these specific lifts. The subgroup $L$ lifts to a subgroup $L_0$ of order $P$ modulo $q$. For $r\in L_0$, $F(rx)+F(x)$ is constant as $x$ ranges through a coset of $L_0$. The sum of this difference over the coset telescopes to zero. Its size is odd, so $F(rx)=F(x)$ everywhere.

The residue 2 is a product of an element of $L_0$ and an element of the subgroup of order $2h$. Multiplying the chosen lifts by the latter permutes them up to signs, and $f(-x)=1+f(x)$ at $x\ne0$. Hence for some scalars $c\ne0,b$,
$$
 F(2x)=cF(x)+b[x\ne0]. \tag{2}
$$

## 2. An impossible Fourier identity

Choose $\eta$ of order $2h$ modulo $q$ and use $u=\eta^{-i}$, $0\le i<h$, for the lifts above. Put $c_i=\theta(u)$ and $R(X)=\sum_i c_i/(1+X^{\eta^i})$, taking any integer representatives for the exponents. At each nonidentity $q$th root $X$, geometric summation gives
$$
 \sum_{x\bmod q}f(x)X^x=\frac1{1+X}.
$$
Thus $R(X)$ is the additive transform of $F$. Taking the transform of (2) at $X^2$ gives
$$
 R(X)+cR(X^2)+b=0. \tag{3}
$$

Let $\zeta$ be a complex primitive $2h$th root of unity. Use formal monomials $T^\alpha$, with $\alpha$ in the additive group of $\mathbb Z[\zeta]$, and coefficients still in characteristic two. Replace $X^{\eta^i}$ by $T^{\zeta^i}$ in (3) and multiply by $\prod_{i<h}(1+T^{\zeta^i})^2$. The resulting polynomial is nonzero. Indeed project exponents to the quotient $\mathbb Z[\zeta]/\mathbb Z$. All terms die except the $i=0$ summand from $cR(X^2)$, which gives
$$
 c c_0\prod_{1\le i<h}(1+T^{\overline{\zeta^i}})^2\ne0.
$$
The quotient is free abelian by the integral power basis. Each indicated exponent is nonzero because $\zeta^i$ is nonrational in the stated range.

Reduction $\zeta\mapsto\eta$ modulo $q$ is defined since $\eta$ has order $2h$ and $q\nmid 2h$. A difference of two distinct formal exponents has the form $\alpha=\sum_{i<h}e_i\zeta^i$, with $|e_i|\le2$. Orthogonality across the odd $k\bmod 2h$ gives
$$
 \sum_{k\ \mathrm{odd}}\left|\sum_{i<h}e_i\zeta^{ik}\right|^2
 =h\sum_{i<h}e_i^2\le4h^2.
$$
These $k$ include all $d$ embeddings. The arithmetic-geometric mean inequality gives
$$
 0<|\operatorname{Norm}(\alpha)|\le(2h/\sqrt d)^d<q.
$$
A zero reduction would make this norm divisible by $q$, so distinct exponents remain distinct.

Reduce exponents modulo $q$. The resulting nonzero polynomial of degree below $q$ vanishes at every nonidentity $q$th root by (3). It also vanishes at 1 if $h\ge2$, since at least one denominator factor remains in each summand. This is impossible. For $h=1$ the cleared expression has degree at most 2 and $q=2P+1\ge7$, so already the nonidentity roots suffice.

## 3. Counting the remaining characters

The cyclic code model for $C_q$ in [the prime-level test](windows.md#3-two-short-intervals-at-the-prime) identifies $\delta_q$ with the degree of the common divisor of the sign polynomials and $Z^{hP}-1$. A common root corresponds to a missing character as above. Thus every common root has order dividing $h_o$. The trivial root never occurs, since a primitive root has odd total sign by the permutation sign argument there. Each root has multiplicity at most $h/h_o$ in $Z^{hP}-1$. The claimed bound follows.

**Implication.** If $h$ is a power of two, [the two-prime projection](mixed_rigidity.md) needs no further rank check for this $q$. More generally, use $K=h-h/h_o+1$ and $T=K(K+1)/2$ in its size condition. In [the repeated-prime setting](windows.md), where $a$ is the radical away from $q$, for $q>100000$ the [inverse-label prime test](inverse.md#4-a-prime-level-consequence-of-inverse-labels) suffices if $2\sqrt{aq} K(K+1)<q-1$. The smaller cases in that setting are treated by [the earlier computation](windows.md#5-independent-checks-and-remaining-question).

## 4. Checks

An [independent direct rank check](upper.py) computes the sign polynomials for every instance of (1) with $q<50000$ and $h\le20$. All 296 instances satisfy the bound. At $q=39719$ with $h=7$, the actual deficiency is 3. The argument therefore permits genuine rank loss. At $q=281474976715169$ we have $h=16$, $P=8796093022349$ and (1) proves full rank without building a matrix. The [output](upper.txt) includes the size and order checks for this example. Run using Python 3 with SymPy.

~~~sh
python3 -B upper.py | diff - upper.txt
~~~

**Scope.** The proof does not bound all prime-level deficiencies and gives no upper bound on the new part at $q^2$. It is preliminary and has not been formalized in Lean. No priority claim is intended. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and writing.
