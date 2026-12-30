# When the inverse character gives another square

**Proof draft for review.** Fix coprime nonzero integers $P,Q$ with nontorsion quotient of the roots of $X^2-PX+Q$. A failure is an index at which no prime outside $P^2-4Q$ first divides $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$ to odd order. Write $q$ for the largest prime of $n>1$, $m=\operatorname{rad}(n)$ and $t=n/m$.

**Claim.** On indices sharing at least one prime with $Q$, every failure satisfies
$$
 \frac{t}{\varphi(m)}\ll_{P,Q}\frac{q}{(\log q)^{\omega(|Q|)}} .
$$
This halves the exponents in the [previous bound](fourth-full.md). In particular every sufficiently large **squareful** index sharing a prime with $Q$ has a witness if its largest prime occurs at least **three** times. The previous general threshold was four occurrences. There is no bound on the number or sizes of the other primes. For example with $P=1,Q=5$ this covers all sufficiently large cubes divisible by five. The starting point can depend on the sequence.

![Two independent sign spaces replace a single orbit](inverse-orbit.svg)

## 1. Why a second component is enough

Suppose the bound fails by a factor tending to infinity. We may take $q\to\infty$ by [fixed-support finiteness](free-prime.md). As in [the earlier proof](fourth-full.md), we need only consider odd $P,Q$ with nonreal roots, $3\nmid t$, $q\equiv-1\bmod24$ and $q^2\mid n$. In fact $3\nmid Q$ by [the single-character argument, §4](one-character.md#4-one-good-coefficient-prime-is-enough-at-a-larger-threshold).

Write $k=m/q$, $G=\mathbb F_q^\times/\{\pm1\}$, $d=(q-1)/2$, $A=\mathbb F_2[G]$, $I$ its augmentation ideal, and $R$ the sign row of $1+\zeta_q+\zeta_q^{-1}$. Star inverts the group elements. Use $D_i,F_i,z$ from [the original angle comparison](original-angle.md), and $D_S=\prod_{i\in S}D_i$ for binary subsets.

The [detected component](one-character.md#1-a-component-detected-by-a-single-unit) gives a nontrivial field summand $V$ on which $R^*$ and the comparison row $f_2$ are nonzero. All $D_S$ on $V$ are squares in $\mathbb Q(\zeta_q)^+$. Let $b$ be the order of the scalar image of $G$ on $V$. We use three facts from [the sign average](one-character.md#5-a-necessary-mersenne-divisor-at-a-cube-full-failure).

* Every coefficient prime $\ell\mid Q$ must act trivially on $V$, or the height ratio stays bounded. Thus $b\ll_Q q/(\log q)^{\omega(Q)}$ by counting small products of those primes. Bounded $b$ is impossible.
* Unless $|V|=b+1$, the mean square estimate gives $t/\varphi(m)\ll_{P,Q} b$, already a contradiction. This step uses only that the ratio divided by $b$ tends to infinity. In detail, the character orbits have normalized weights grouped from $v_\ell(Q)\log\ell/\log Q$. If there are at least two available orbits, any nonempty group differs from another disjoint group, possibly empty, by at least $1/(Q\log Q)$ by comparing distinct integer products at most $Q$. The [Lean calculation](MersenneBias.lean) gives some nonzero subset with absolute bias at least $1/(Q\log Q\sqrt{2b})$. A trivial character instead gives constant positive bias on average for large $b$.
* Thus $b=2^r-1$, where $r$ is odd because $3\nmid d$. The inverse component $V^*$ is distinct from $V$. Indeed equality would require $2^i\equiv-1\bmod b$, whereas the order of two divides the odd number $r$.

If $D_S$ is square on $V^*$ too, all subsets of $V\oplus V^*$ give squares by cancelling intersections. The kernel of the scalar action is the same on both components. Its odd order forces it to fix each of the two square roots of each product. These roots therefore lie in the same degree-$b$ field. With $(b+1)^2$ subsets and at most $b\omega(Q)$ small places, the [Gram comparison and height estimate](odd-return.md#3-a-short-product-with-biased-signs) give bias $\gg_Q b^{-1/2}$ on a nonempty symmetric difference and $t/\varphi(m)\ll_{P,Q}b$. Here the vectors are the local signs of the roots of $F_S(z)$ relative to their series, obtained from the roots of $D_S$ by dividing by the corresponding power of the characteristic root. The common subgroup fixes the polynomials too. The difference is proper since every subset is even and $d$ is odd.

## 2. A prime of the index supplies the inverse component

Let $w$ be the reference root of unity from [the dyadic comparison, §2](original-angle.md#2-from-positive-products-to-squares), of order three or six. Put
$$
 H_i=w^{-\varphi(k)}F_i(w)
     =\prod_{e\mid k}(w^e+w^{-e}-\eta_{ei})^{\mu(k/e)},
 \qquad \eta_j=\zeta_q^j+\zeta_q^{-j}.
$$
The square classes of the adjusted ratios $(D_i/H_i)/(D_j/H_j)$ are unramified at finite places. The [twice-applied row argument](squareful-complex.md#1-removing-real-signs) consequently makes $D_S/H_S$ a square for every $S\in R^2 I$. This includes $V^*$ since $R^*$ is nonzero on $V$.

Take $p\mid k$, $p>3$. Suppose $h_p$ acts trivially on $V$ and hence also on $V^*$. In the formula for $H_i$, pair $e$ and $ep$ for every $e\mid k/p$. Their reference traces coincide since $p\equiv\pm1\bmod6$. Their exponents are opposite. For every $S\in V^*$ multiplication by $p$ permutes $S$, so the factors cancel **exactly** in $H_S$, giving $H_S=1$. Thus all products on $V^*$ are squares, the contradiction in §1. The same argument works for $p=2$ when $t$ is even, since then $w$ has order three.

For the claim at the start, choose a common prime of $n$ and $Q$. Eventually it is smaller than $q$ and exceeds three, so it both acts trivially by §1 and cannot act trivially by §2. Finally, on squareful indices with at least three copies of $q$, $t/\varphi(m)\ge q$, proving the stated consequence.

## 3. What every surviving cube-full failure would require

Now drop the common-prime hypothesis. On an unbounded sequence of cube-full failures the same growth contradiction applies since $t/\varphi(m)\ge q$. Then $3\nmid n$. On the [unique surviving component](one-character.md#5-a-necessary-mersenne-divisor-at-a-cube-full-failure) every prime of $k$ acts nontrivially, even though all coefficient primes act trivially. In particular no prime of $k$ can belong to the subgroup generated by the coefficient primes modulo $q$ up to sign.

We also have $R=0$ on $V$, while $R^*\ne0$ there. To see this, write $Y$ for the sign row of $D_1$. The cross-index identity gives $f_2Y^* I=0$, so $Y^*=0$ on $V$. If $R$ were nonzero there, $D_S/H_S$ would be square on $V$, forcing the reversed sign row of $H_1$ to vanish there as well. Yet that row equals
$$
             \prod_{p\mid k}(1+h_p)\,R^*
$$
on nontrivial components when $w$ has order three, by the formula in §2. For order six, $k$ is odd and prime to three. The same formula has an extra factor $1+h_2$ by $1-\eta_x=-(1+\eta_{2x})/(1+\eta_x)$. In this case $h_2$ also acts nontrivially on $V$, since otherwise that identity gives $H_S=1$ for $S\in V^*$ by permutation again. Thus the displayed projection with any required extra factor is nonzero.

The [second conductor argument](second-conductor.md) imposes an additional equality for each smaller odd prime. We cannot yet show the equalities are incompatible. No claim of a universal threshold or a last failure follows.

**Verification.** Run `lean -DwarningAsError=true MersenneBias.lean` in the project environment. See the [axiom list](mersenne-bias.txt). Lean covers the finite character calculation, including the exact single-orbit average $-1/b$. The arithmetic, local comparisons and height estimates are paper arguments. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and tests.
Run `python3 audit_inverse.py` with SymPy to evaluate the cancelling products over finite fields and compare the two matrix tests of [the simple-prime argument](opposite-sign.md).
