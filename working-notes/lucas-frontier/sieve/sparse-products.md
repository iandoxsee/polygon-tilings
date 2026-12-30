# Using fewer factors in the Lucas square test

**Proof draft for independent review.** For fixed coprime nonzero integers $P,Q$ let $a,b$ solve $X^2-PX+Q=0$, with $a/b$ not a root of unity. In $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$, a failure means no prime outside $P^2-4Q$ first divides at $n$ with odd valuation. Put
$$
 m=\operatorname{rad}(n),\quad t=n/m,\quad W=\log_2\max(|a|,|b|),\quad
 \rho=\frac{\log_2|Q|}{2W},\quad f(x)=1-\sqrt{1-x^2}.
$$
Assume $|Q|>1$ and either $PQ$ is even or $3\mid t$. For $w=\omega(|Q|)$, the number of distinct primes dividing $Q$, put
$$
              r_w=\frac{1-(11/15)^{2^w}}2 .
$$

**Claim.** On any sequence of such failures tending to infinity,
$$
            \limsup \frac{t}{\varphi(m)}
                    \le \frac{r_w}{4W f(\rho)}.                 \tag{1}
$$
For nonreal roots $\rho=1$. Along the subsequence with largest prime $q\equiv1\pmod4$, one may then replace $r_w$ by $r_w(1-r_w)$. For real roots with both coefficients odd we already have [the stronger theorem](../../lean/proof.md).

The [real](squareful-real.md) and [nonreal](squareful-complex.md) estimates used $1/2$ in place of $r_w$. When $|Q|$ is a prime power, this falls to $52/225$, about 23.1%. For two primes it falls to $17992/50625$, about 35.5%. These numbers describe the fraction of **polynomial factors** used in the proof.

![Eight small intervals select signs. Pairing two copies reduces the degree needed in the proof.](sparse-products.svg)

## 1. A sparse starting pattern

Use [the real construction, §1](squareful-real.md#1-the-square-products). Along a hypothetical counterexample sequence to (1), pass to a subsequence above the claimed bound by a fixed margin. Then $q\to\infty$ by [fixed-support finiteness](free-prime.md), and $t\to\infty$. Write $k=m/q$, $G=\mathbb F_q^\times/\{\pm1\}$ of size $d$, $L=\mathbb Q(\zeta_q)^+$ and $z=(b/a)^t$. Each block
$$
 F_i(X)=\prod_{j=\pm i}\prod_{\operatorname{ord}(\xi)=k}(1-\zeta_q^j\xi X),
 \qquad D_i=a^{2t\varphi(k)}F_i(z)
$$
has polynomial degree $2\varphi(k)$. In the binary group ring write $h_i$ for the element indexed by $i$, $I$ for the even subsets and $\mathcal W$ for the even subsets $S$ with $D_S=\prod_{i\in S}D_i$ square in $L$. Use analogous notation for $F_S$.

For the sign row $R$ of any product of real sine units $E_j$ of odd index,
$$
   RI\subseteq\mathcal W \quad\text{for real roots},\qquad
   R^2 I\subseteq\mathcal W \quad\text{for nonreal roots}.
$$
Indeed [polarization](polarization.md) works for each $E_j$, hence by linearity for their product. In the nonreal case apply [the Hilbert pairing first](squareful-complex.md#1-removing-real-signs). The assumption on $PQ,t$ gives the dyadic assertion in that step.

Use the list $A=(2,3,4,5,7,10,12)$, replacing each even $j$ by $q+j$ in the unit. The four extra terms in the sign bit cancel. The bit at $i$ is $B(i/q)$ where
$$
                B(x)=\sum_{j\in A}\lfloor jx\rfloor\pmod 2 .
$$
The function is periodic of period one and even away from its jumps. In the lower half it is one on
$$
 (1/12,1/10),\quad(1/7,1/6),\quad(2/7,3/10),\quad(5/12,3/7)
$$
up to endpoints, as one checks at the multiples of $1/j$. Reflection gives total length $2/15$. A search for sparse products suggested the list. No optimality assumption is needed.

## 2. Use each difference twice

Choose positive integers $j_\ell$ for the distinct primes $\ell\mid Q$ and write
$$
        T=R\prod_{\ell\mid Q}(1+h_\ell^{-j_\ell}),\qquad
        S=R\prod_{\ell\mid Q}(1+h_\ell^{-2j_\ell}).
$$
For real roots start with $T\in\mathcal W$. For nonreal roots start with $T^2\in\mathcal W$, using group-ring squaring. The goal is $S$ in the first case and $S^2$ in the second.

Carry along one square root $Y^2=F_T(z)$ in $L(a)$, with $T^2$ replacing $T$ in the nonreal case. To apply $1+h$ to any current pair $(J,Y)$ take
$$
             (J\triangle hJ,\ Yh(Y)/F_{J\cap hJ}(z)).
$$
At a small place the sign relative to the series with constant term one multiplies with the corresponding sign at the translated place. At a large place first divide the root by $z^{\varphi(k)|J|}$ and use the series at $1/z$. The intersection correction gives the same rule by reciprocity. See [the local calculation](squareful-real.md#2-a-space-where-the-finite-signs-agree) for convergence and the decomposition groups.

Apply each difference in $T$ again, using $h=h_\ell^{-j_\ell}$, or its square in the nonreal case. At every place over $\ell$ the automorphism fixes the place, so the two signs multiply to $+1$. Later operations preserve this since they permute the places above $\ell$. This uses the **same** global root throughout. The final support is as claimed since $(1+h)^2=1+h^2$ in characteristic two. All contributing finite places now match. This also removes the earlier bounded codimension loss, as detailed in the [audit](squareful-audit.md).

## 3. Keep the degree low without sacrificing the real signs

For any fixed step function $C$ of period one taking values zero and one, of mean $p$, the mean of $C(x)+C(Nx)$ modulo two tends to $2p(1-p)$ as the integer $N$ tends to infinity. On each constant interval the integral of $C(Nx)$ differs from $p$ times the interval length by at most $2/N$. This is a deterministic estimate.

On the grid $i/q$, multiplication of a row by $h_\ell^{-2j}$ dilates its argument by $\ell^{2j}$. Choose the exponents successively large, keeping each fixed while selecting the next. Starting at $2/15$, iterate $p\mapsto2p(1-p)$ once per prime. This squares $1-2p$, giving $r_w$. After fixing the exponents let $q\to\infty$ to pass from the grid to the integral. Thus the relative weight of $S$ can be made arbitrarily close to $r_w$. At the last prime the same holds simultaneously if we replace its exponent by **any** of the first $M$ positive multiples, for fixed $M$. Each of the finitely many grids converges and all the corresponding dilations exceed the required lower bound.

In the real case let $h=h_\ell^{-2j_\ell}$ for that last prime. Take the root just produced for the first multiple. Multiply it by its first $s-1$ successive translates under $h$, removing duplicate factors as in §2. The supports telescope by
$$
          (1+h+\cdots+h^{s-1})(1+h)=1+h^s.
$$
Finite agreement persists. Every removed factor is positive at real places, and the degree normalization at a large place obeys the same sign rule. Thus for either end the new sign is the product of $s$ successive signs.

At each real embedding form the $M+1$ prefix products of lengths $0,\ldots,M$. The square of their sum is nonnegative, so the sum of all pairwise products is at least $-(M+1)/2$. Average with the normalized archimedean height weights. They are invariant under $h$. Each distance $s$ contributes $M+1-s$ times the mean sign at length $s$. Hence for some $1\le s\le M$ that mean is at least $-1/M$. This is the [formalized averaging step](SparseAverage.lean).

For nonreal roots there are no archimedean signs to match. If $d$ is odd, squaring permutes the positions of $S$. If $d$ is even, positions $i$ and $ui$ collide, where $u^2=-1\bmod q$. The points $(i/q,ui/q)$ become equidistributed modulo one by [the two-dimensional calculation](squareful-complex.md#2-squaring-the-row-cannot-erase-all-the-differences). For a fixed pattern of mean $p$ the two bits disagree with limiting frequency $2p(1-p)$, and each pair contributes only one position. Thus the new fraction is $p(1-p)$.

First make the tolerances small and $M$ large, then fix the exponents, then take $q$ sufficiently large. A diagonal choice gives the indicated limiting relative degrees and a real mean sign at least $-o(1)$. In particular the selected sets are eventually nonempty.

## 4. Height comparison

The final degree $D$ is $2\varphi(k)$ times the selected size. It is divisible by four since the selected set is even. The matching weight on the two lists of places together is at least $1+\rho-o(1)$, from $2\rho$ at finite places and at least half the remaining weight up to $o(1)$. The [varying-field height argument](squareful-real.md#4-a-height-comparison-for-the-selected-product) needs only a nonempty even set of positive limiting relative size with this matching weight. Its averaged error $O(\varphi(k)\sqrt q\log q)$ is still $o(D)$. It gives
$$
                \limsup tW/D\le 1/(4 f(\rho)).
$$
For $\rho=1$ use [the complex limiting argument](squareful-complex.md#3-no-weight-is-lost-at-infinity). Substitution of $D/\varphi(m)$ proves (1) and its refinement.

## 5. The test at half the previous threshold

For real roots at $t\ge\varphi(m)/2$ the [earlier calculation](escape.md#2-a-coefficient-bound-for-fixed-singleton-primes) left 54 possible normalized pairs $(|P|,Q)$ for infinitely many failures. All have $|Q|$ a prime power. Writing $L_0=\log_2|Q|$, (1) requires
$$
     2W f(L_0/(2W))\le r_1,\qquad
     L_0^2\le 4r_1 W-r_1^2 .
$$
The second form is equivalent since $2W>r_1$ here. [Exact rational intervals](audit_sparse_density.py) leave just
$$
                    (8,-3),\quad(8,3),\quad(10,3).
$$
A [separate decimal evaluation](check_sparse_density.py) gives the same three. These are survivors of inequalities. They need not have any actual failures.

### One pair remains for a single factor of three

Suppose the product of primes occurring **exactly once** in $n$ is 3. By [the previous bound](escape.md#1-how-much-repetition-can-a-failure-contain), any sufficiently large real-root failure here has $n=3h^2$ with $h$ odd, squarefree and prime to three. Then $t/\varphi(m)=h/(2\varphi(h))\ge1/2$. We show that the first two pairs above are impossible. In particular for **each fixed real sequence except possibly $(|P|,Q)=(10,3)$**, every sufficiently large index of this type has a witness.

Take $P=8$ and $Q=\pm3$. The [return argument](return-rank.md) forces $C_n=\Phi_n(a,b)=y^2$ with $y$ a positive integer. Every prime $\lambda\mid y$ is odd, prime to $Q\Delta$, and has reduced order $n$ for $a/b$, where $\Delta=P^2-4Q$. Indeed a returning index prime is excluded, and the other assertions follow from the order test. We will prove $y\equiv1\bmod3$.

* For $Q=-3$, Frobenius fixes $a^n=b^n$ modulo $\lambda$, so $Q^n$ is a nonzero square in the prime field. Since $n$ is odd, quadratic reciprocity gives $(\lambda/3)=(-3/\lambda)=1$.
* For $Q=3$, we have $\Delta=4\cdot13$. Since $3\mid n$ and $n\mid\lambda-(\Delta/\lambda)$, multiplying with multiplicities gives $y\equiv(\Delta/y)=(y/13)\bmod3$ by reciprocity. At 13 both roots reduce to 4. Thus $y^2\equiv 4^{\varphi(n)}\bmod13$ since $\Phi_n(1)=1$ for mixed $n$. Both possible signs of $4^{\varphi(n)/2}$ are squares modulo 13.

Now use the **whole** polynomial $\Phi_m$ at $z=(b/a)^t$. At the small and large ends its normalized roots are $y/a^{\varphi(n)/2}$ and $y/b^{\varphi(n)/2}$. Both are positive at infinity since $\varphi(n)/2$ is even. At each contributing finite place, above three, the denominator uses the unit root raised to an even power, hence is one modulo three. The congruence for $y$ therefore selects the positive series at both ends. The [matching-weight argument](reciprocal.md#1-align-the-signs) with weight two gives $\limsup tW/\varphi(m)\le1/4$, impossible since $W/2>1/4$.

For $(10,3)$ the discriminant is 88. The same reduction does not fix the sign of the Jacobi symbol. The [quadratic norm argument](three-sign.md) resolves that last sign at 13 and treats all three pairs together whenever $3\mid n$. The three-pair statement applies without $3\mid n$, while the norm argument uses the factor three.

## Verification and limits

Run **python3 audit_sparse_density.py** and **python3 check_sparse_density.py**. In the Lean 4.24.0 environment run **lean -DwarningAsError=true SparseAverage.lean** and the same command for [FrobeniusDefect.lean](FrobeniusDefect.lean). The [axiom log](sparse-lean.txt) covers averaging and an abstract simultaneous orientation argument assuming the branch and lift data. The arithmetic inputs and height comparison remain paper arguments. [A separate bound](sparse-rank.md) treats some families where $t/\varphi(m)$ tends to zero. None of these estimates resolves unrestricted squarefree indices.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof drafts, verification and exposition. No priority claim is intended.
