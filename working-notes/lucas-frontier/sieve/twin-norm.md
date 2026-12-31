# Two norms and at most one prime from the index

**Research draft.** The same argument works on both sides of the real-root boundary. The final implication from an odd product of two coprime nonsquare factors to a witness is [proved in Lean](TwinNorm.lean). Constructing the factors here and checking their residues remain written mathematics. Independent review and priority assessment are pending. Ian Doxsee used Astra 6.3 extensively for the research, writing, formalization and tests.

Fix coprime nonzero integers $P,Q$. Write $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$, $\Delta=P^2-4Q$. A witness at $n$ is a prime outside $\Delta$ that first divides the sequence at positive index $n$ and has odd valuation there. In all the applications below $|Q|>1$, so $P^2/Q-2$ is a nonintegral rational and cannot be the trace $\gamma+\gamma^{-1}$ of a root of unity. Here $\gamma$ is the ratio of the characteristic roots. The sequence therefore has no zero terms at positive indices.

**Idea.** A product can be a square modulo eight while both factors are nonsquares. Keep both integer factors. Each of their absolute values forces a prime to odd order. Coprimality makes these two primes different. At most one can divide the index, so one survives. This avoids controlling the signs of the Lucas terms for nonreal roots.

![At index five the two norm factors exhibit two witnesses for P=1 and one for P=3.](twin-norm.svg)

## Statements

Let $s(b)$ denote the product of the primes occurring to odd exponent in a positive integer $b$. For each row below, at the indicated index there is a witness $\ell\equiv3$ or $5\pmod8$. The conclusion includes both $\Delta>0$ and $\Delta<0$ whenever the coefficients allow them.

**A. Exactly four factors of two in Q.** Let $Q=16q$ with $q$ odd, possibly negative. Let $m>3$ be odd and squarefree with $s(|q|)\mid m$, and require $s(\Delta)\mid m$ if $Q<0$. Assume $4\mid\varphi(m)$ **or** $P\equiv\pm1\pmod8$. Use $n=m$ for signed $q\equiv1\pmod4$ and $n=2m$ for $q\equiv3\pmod4$.

This extends the range of the [real norm argument](norm-sixteen.md). In particular $(P,Q)=(1,16)$ works at every odd squarefree $m>3$.

**B. Even P and odd positive Q.** In both rows take $m=p^a r^b$ with **arbitrary positive exponents** and distinct odd primes $p,r$. Use $n=m$ if $Q\equiv1\pmod4$ and $n=2m$ otherwise.

| First coefficient | Second coefficient | Conditions on the index primes |
|---|---|---|
| $4\mid P$ | $Q\equiv3,5\pmod8$ | $p,r\equiv3\pmod4$ and $s(Q)\mid pr$ |
| $P\equiv2\pmod4$ | $Q=p u^2$, $u$ odd, $p\equiv3,5\pmod8$ | $r$ is a quadratic nonresidue modulo $p$ |

For instance take $Q=3$ and $r=11$. Both rows apply in their respective parity classes, giving every $n=2\cdot3^a11^b$ for **every even P coprime to 3**. This includes $(2,3)$ with nonreal roots and $(4,3)$ with real roots. One can replace 11 by any prime congruent to 11 modulo 12.

In A and B, if the largest prime of $m$ is $1$ or $7\pmod8$, or does not divide $U_n$, there are at least **two** such witnesses. The unqualified two-witness conclusion is false at $(P,Q,n)=(3,16,5)$ since $U_5=-95$ and $5\mid\Delta$.

## 1. A criterion independent of the signs

Write $m$ for the odd part of $n=m$ or $2m$, and $L$ for the largest prime of $m$, so $L\ge5$ here. Let $C_n=\beta^{\varphi(n)}\Phi_n(\alpha/\beta)$ for the two characteristic roots. Suppose
$$
 C_n=A B,\qquad A,B\in\mathbb Z,\qquad A,B\equiv3\text{ or }5\pmod8,\qquad \gcd(A,B)=1.
$$
Each absolute value is again 3 or 5 modulo eight. Since the residues 1 and 7 form a subgroup of the odd residues, each has a prime 3 or 5 modulo eight to odd order. These primes are distinct.

Recall the order argument in [CycloOrder](../../lean/FirstPrimes/CycloOrder.lean). For an odd prime $l\mid C_n$ we have $l\nmid Q$ by reduction of the homogeneous polynomial. Modulo a prime above $l$, the order of the root ratio is $n/l^{v_l(n)}$ by cyclotomic reduction. It divides $l-1$ or $l+1$, since Frobenius fixes or interchanges the roots. Thus $l<L$ cannot divide both $C_n$ and $n$. Away from $n$ the order is exactly $n>2$, so the roots are distinct modulo $l$, and $l$ divides $U_j$ exactly at multiples of $n$. Its valuation in $U_n$ is unchanged from $C_n$ by the divisor product for $U_n$. This proves the criterion and the two-witness refinement.

We will use the following fact to prove coprimality. If $L\mid C_n$, put $H=n/L$. The two sampled roots $\alpha^H,\beta^H$ coincide at a nonzero residue modulo a prime above $L$. Hence $V=\alpha^H+\beta^H$ is a unit there and $D=V^2-4Q^H$ is an integer divisible by $L$. Since $C_n\mid U_n/U_H$, the binomial identity
$$
 2^{L-1} U_n/U_H=\sum_{j=0}^{(L-1)/2}\binom{L}{2j+1}V^{L-2j-1}D^j
 \equiv LV^{L-1}\pmod{L^2}
$$
gives $v_L(C_n)=1$. The $j=1$ coefficient is divisible by $L$ because $L\ge5$.

## 2. The two factors

Let $z$ be a primitive $m$th root, $K=\mathbb Q(z+z^{-1})$, $d=\varphi(m)/2$, $x=z^2$ if $n=m$ and $x=-z^2$ otherwise. Write $\xi=x+x^{-1}$. Then $x$ has order $n$ and
$$
 C_n=N_{K/\mathbb Q}(P^2-Q(2+\xi)).
$$
This follows by pairing inverse primitive roots. Write $N$ and $\mathrm{Tr}$ for norm and trace from $K$.

In A use exactly the [signed radical construction](norm-sixteen.md#1-which-field-contains-the-two-factors) with positive parameter $|q|$. For $Q>0$ put $w=P$ and $T^2=|q|(2+\xi)$. For $Q<0$ put $w=\sqrt\Delta$ and $T^2=|q|(2-\xi)$. In each case $w,T$ belong to the real cyclotomic field, even when the recurrence has nonreal roots. Take $A=N(w+4T)$ and $B=N(w-4T)$.

In B take $w=P$ and
$$
 T=\begin{cases}
 \sqrt Q(z+z^{-1})& Q\equiv1\pmod4,\\
 \sqrt{-Q}(z-z^{-1})& Q\equiv3\pmod4.
 \end{cases}
$$
The odd squarefree part of $Q$ divides $m$. Quadratic Gauss sums place the radical in $\mathbb Q(z)$ and complex conjugation fixes $T$. Now $T^2=Q(2+\xi)$. Take $A=N(T+P)$ and $B=N(T-P)$. Here $d$ is even, so changing the sign of the second factor does not affect the product.

In both constructions $AB=C_n$. Once the residues are proved the factors are odd. No prime of the index divides both, by §1. For a prime $l$ away from the index dividing both, reduce at a single prime above $l$. There are embeddings killing a conjugate of each factor. Both kill the corresponding conjugate of $P^2-Q(2+\xi)$, so both give the same reduced value of $\xi$. The primitive roots remain distinct on reduction since $l\nmid n$. Equality of their sums with their inverses identifies the inverse pair, hence the embeddings agree on $K$. Subtraction or addition now forces $T$ to vanish. Its square would force $x$ to reduce to $1$ or $-1$, impossible for order $n>2$. This proves coprimality.

## 3. The first residue calculation

In A the radical construction gives $w\equiv1$ and $T\equiv z+z^{-1}$ modulo two in the full cyclotomic order. Thus $\mathrm{Tr}(T)\equiv\mu(m)\equiv1\pmod2$. Expanding the two products yields
$$
 N(w\pm4T)\equiv N(w)+4\pmod8.
$$
For even $d$, $N(w)=P^d$ or $\pm\Delta^{d/2}$, both $\pm1\pmod8$. For odd $d$, squarefree $m$ is a prime congruent to 3 modulo 4. In the negative case $s(\Delta)\mid m$ and $\Delta\equiv1\pmod4$ force $\Delta$ to be a square. Its square root is $\pm P\pmod8$ because $\Delta\equiv P^2\pmod{16}$. The extra condition on $P$ therefore gives $N(w)\equiv\pm1$ for odd $d$ as well. This gives 3 or 5 for both norms.

## 4. The second residue calculation

In B set $t=\mathrm{Tr}(1/T)$ and let $e_2$ be the second elementary symmetric function of the conjugates of $1/T$. Work with odd denominators. Since $m$ contains two distinct odd primes, $\Phi_n(-1)=1$, so $N(T)=\pm Q^{d/2}$ is odd. Expansion gives
$$
 N(T\pm P)\equiv N(T)(1\pm Pt+P^2e_2)\pmod8.
$$

**Parity of the trace.** Modulo two, $T$ reduces to $z+z^{-1}$ by the Gauss sum argument. Put $u_j=1/(1+z^j)$ for units $j$ modulo $m$. Then $1/(z^j+z^{-j})=u_j+u_{2j}$ and $u_{-j}=1+u_j$ modulo two. Sum over representatives of the inverse pairs. The sums cancel except for one unit each time doubling reverses a representative. Thus $t$ modulo two is the parity of the number of reversals. This is precisely the sign bit of the permutation of all units by doubling, since permuting whole pairs is even. This permutation consists of equal cycles whose length divides $\operatorname{lcm}(\varphi(p^a),\varphi(r^b))$. Their number is even, so $t$ is even.

When $4\mid P$ both norms are therefore $\pm Q^{d/2}$ modulo eight. The two primes congruent to 3 modulo four make $d/2$ odd, proving the first row of B.

**One more bit when $P\equiv2\pmod4$.** First $e_2$ is even. In fact
$$
 t^2-2e_2=\mathrm{Tr}(1/T^2)=
 \begin{cases}J_2(m)/(8Q)&n=m,\\ J_2(m)/(24Q)&n=2m,\end{cases}
 \quad J_2(m)=\prod_{l^c\parallel m}l^{2c-2}(l^2-1).
$$
To see this, sum $1/(2\pm y\pm y^{-1})$ over all $M$th roots for odd $M$, omitting 1 for the minus sign. The sums are $M^2/4$ and $(M^2-1)/12$ respectively, by differentiating the logarithmic derivative of $X^M-1$ at $-1$ or of $(X^M-1)/(X-1)$ at 1. Möbius inversion restricts to primitive roots and inverse pairing halves the sum. Each of the two prime factors contributes a multiple of 8 to $J_2(m)$, which suffices.

Let $k=m/p$, $\chi(r)=(r/p)=-1$, and $t_p$ be the same trace at level $p$ with the same radical and root $z^k$. Now $t_p$ is odd by the doubling argument, since multiplication by 2 on the nonzero residues modulo $p$ is odd when $(2/p)=-1$ (equivalently by Gauss's lemma). Put $\epsilon(j)=(-1)^{(j-1)/2}$ in the plus case $p\equiv5\pmod8$, and 1 in the minus case $p\equiv3\pmod8$. Then
$$
 t=\big(k\epsilon(k)-(k/r)\epsilon(k/r)\chi(r)\big)t_p.
$$
Indeed for odd $j$ the sum of $1/(x\pm x^{-1})$ over $x^j=y$ is $j\epsilon(j)/(y\pm y^{-1})$. This follows by partial fractions at $\pm i$ or $\pm1$ and the logarithmic derivative of $X^j-y$. Sum over all lifts of each nonzero residue modulo $p$ and discard the multiples of $r$. The discarded lifts have level $m/r$ and their radical differs by the character $\chi(r)$, by the Galois action on the quadratic Gauss sum. Both full sums count inverse pairs twice. This proves the formula.

If $p\equiv5\pmod8$, then $d/2$ is even and $j\epsilon(j)\equiv1\pmod4$ for each odd $j$. Hence $t\equiv2\pmod4$. Both norms have residue $\pm5$. If $p\equiv3\pmod8$, the trace has residue $(k/r)(r+1)t_p$ modulo four. For $r\equiv1\pmod4$ it is 2 and $d/2$ is even. For $r\equiv3\pmod4$ it is 0 and $d/2$ is odd. Either way both norms are 3 or 5 modulo eight. This proves the second row.

## Audit and limits

[The script](audit_twin_norm.py) checks the final witness prediction directly on 13,256 inputs, including 4,857 with nonreal roots. It removes the discriminant and all earlier primes using maximal proper divisor indices, then tests the remaining integer for squareness. It also factors 659 small residual values and checks the predicted residue classes, including 539 tests where the stronger two-prime prediction applies. These counts overlap. Run with Python 3.10+ and SymPy, with assertions enabled.

[The Lean file](TwinNorm.lean) imports SplitLucas from the [standalone Lean project](https://github.com/iandoxsee/lucas-primitive-divisors/tree/2f025205906df7e2f9050c8910c40ea7d551108e). After building that project with `lake build FirstPrimes`, run `lake env lean -DwarningAsError=true /absolute/path/to/TwinNorm.lean` from its root. Both two_factors and two_residues compiled under Lean 4.24.0 with only propext, Classical.choice and Quot.sound. They require nonvanishing at positive indices, the factorization of the absolute cyclotomic part and the coprimality and nonsquare or residue hypotheses. The tables above have no end-to-end formalization yet.

Neither result excludes an infinite sequence of failures at other indices. In A the trace vanishes for nonsquarefree $m$. In B the odd power of $Q$ or the trace correction is lost in general when more primes are added. The example $(2,3)$ at $n=42$ gives $C_{42}=-167$, whose only prime is 7 modulo 8. Here $7$ is a square modulo 3. Dropping the character condition would invalidate the specified prime residue conclusion.
