# A quadratic bound for the extra square class at arbitrary Pell indices

**Proposed theorem for independent review.** Write $P_0=0$, $P_1=1$, $P_{j+2}=2P_{j+1}+P_j$ and $L_m$ for the [primitive Pell factor](pell-result.md). Suppose $q$ is an odd prime dividing $m$ and $qL_m$ is a square. Remove **all** copies of $q$, writing $m=rq^b$ with $q\nmid r$. Then

$$
r>2,\qquad q\equiv1\pmod8,\qquad
q\ge 2s^2-5s+3,\qquad s=\operatorname{lcm}(2,r).
$$

In fact $q\equiv1\bmod 2s$, so the last bound can be rounded up in that progression. This extends the [two-prime obstruction](pell-pair-powers.md) to any number of prime factors and either parity. A further test is that **all** $P_1,\ldots,P_{r-1}$ are nonzero squares modulo $q$.

~~~text
Index m                 3 × 5 × q^b           4 × 3 × 5 × q^b
After removing q             15                       60
Group size s                 30                       60
Lower bound on q          1,653                    6,903
~~~

The table illustrates the polynomial bound before rounding or testing the Pell numbers. For the domino application, if $L_m$ is odd and nonsquare, the only way it can lack an outside prime of odd valuation is for $qL_m$ to be square for the largest prime $q$ of $m$, by the [order argument](pell-result.md#assembling-all-powers). This note restricts that possibility. It does not exclude ordinary squares $L_m$.

The same proof also gives a result for Lucas sequences below. Ian Doxsee used Astra extensively for exploration, derivation, checking and writing. We make no claim of priority.

The [prime sieve and counting argument](paley-sieve.md) apply the test to every odd prime below $2^{32}$ and give an asymptotic bound on the primes that could survive.

## 1. A local Jacobi calculation

Write $o(n)$ for the odd part of a positive integer $n$, and use Jacobi symbols with positive odd denominators, including the value 1 at denominator 1. Let

$$
V_0=0,\quad V_1=1,\quad V_{j+2}=2C V_{j+1}-D V_j
$$

where $C$ is a positive odd integer and $D=\pm1$. For $q\equiv1\bmod8$ prime and $\gcd(qa,b)=1$ we claim

$$
\left(\frac{V_{qa}/V_a}{o(V_b)}\right)=
\begin{cases}
1&D=-1,\\
\left(\frac{q}{o(b)}\right)&D=1 .
\end{cases} \tag{1}
$$

Here and in this section $a,b$ are positive local indices. The addition formula gives divisibility and $\gcd(V_i,V_j)=V_{\gcd(i,j)}$ by Euclidean reduction since successive terms are coprime. Doubling gives $V_{2j}=2C_j V_j$ with $C_j$ odd, by the companion recurrence $C_0=1,C_1=C$. Odd terms are odd, hence $v_2(V_j)=v_2(j)$.

First suppose $b$ is odd. For odd $a$ coprime to $b$ one has

$$
\left(\frac{V_a}{V_b}\right)=
\begin{cases}
1&D=-1,\\
\left(\frac{a}{b}\right)&D=1 .
\end{cases}
$$

Indeed the companion matrix to the recurrence raised to $b$ is scalar modulo $V_b$, and its square is $D^b I$ there by the determinant. Thus shifting the numerator index by $2b$ multiplies the term by $D^b$ modulo $V_b$. Also $V_{-a}=-D^{-a}V_a$. For $D=-1$ the odd terms are 1 modulo 4, so the signs are immaterial. For $D=1$ odd terms are congruent to their indices modulo 4, so both the reflection and the reciprocity signs match ordinary Jacobi symbols of indices. Reduce the larger index up to sign modulo twice the smaller one, then interchange. This descends to 1.

For even $a$ with $b$ odd, the scalar for a shift by $b$ cancels between $V_{qa+b}$ and $V_{a+b}$. Their indices are odd, proving (1) for odd $b$. To handle an even denominator we record the individual symbols for even $a$ and odd $b$. The scalar for a shift by $b$ has symbol $(V_{b+2}/V_b)(V_2/V_b)$. Here $(C/V_b)=1$ since $V_b\equiv(-D)^{(b-1)/2}\bmod C$ and reciprocity gives the compensating sign. Also $(2/V_b)=(2/b)$ since for odd $b$, $V_b\bmod8$ is $b\bmod8$ for $D=1$ and follows $1,5,5,1$ for $D=-1$ at $b=1,3,5,7\bmod8$. These patterns follow directly by recurrence since $C$ is odd. Consequently for even $a$,

$$
\left(\frac{V_a}{V_b}\right)=
\begin{cases}
\left(\frac{2}{b}\right)&D=-1,\\
\left(\frac{a}{b}\right)&D=1 .
\end{cases}
$$

Finally let $b$ be even, so $a$ is odd. Interchange $V_a$ and $V_{qa}$ separately with $o(V_b)$ by reciprocity. The signs cancel because $V_a\equiv V_{qa}\bmod8$, as do the factors from restoring powers of 2 to $V_b$. Apply the last display to $(V_b/V_{qa})(V_b/V_a)$. For $D=-1$ this gives 1. For $D=1$ it gives $(b/q)=(q/o(b))$, proving (1).

## 2. Cancellation across the divisors of the index

More generally let $U_j$ be defined by the local recurrence with $C=c$ a positive odd integer and $D=-1$. Set

$$
\alpha=c+\sqrt{c^2+1},\quad \beta=c-\sqrt{c^2+1},\qquad
B_m=\Phi_m(\alpha,\beta)=\prod_{i\mid m}U_i^{\mu(m/i)}\quad(m>2).
$$

Here $\Phi_m$ denotes the homogeneous cyclotomic polynomial. For $c=1$ these are the Pell quantities. Suppose $qB_m$ is a square and $m=rq^b$ as before, **assuming $r>2$**. In characteristic $q$ the reduction of $\Phi_m$ is $\Phi_r^{\varphi(q^b)}$. Thus $\rho=\alpha/\beta$ has order exactly $r$ over the residue field, and $q\mid U_k$ exactly when $r\mid k$. The roots are units and distinct since $r>2$. For Pell, $r=1,2$ are impossible since neither $2\sqrt2$ nor 2 vanishes at an odd prime.

We have $B_m\equiv1\bmod8$. For odd $m$, the odd-index values modulo 8 above are multiplicative, so the Möbius product is 1 as $m$ has at least two prime factors. For $m=2^j u$ with $u>1$ odd, put $X_i=(\alpha^i+\beta^i)/2$. Doubling gives

$$
B_m=\prod_{d\mid u}X_{2^{j-1}d}^{\mu(u/d)} .
$$

For odd $d$, $X_d\equiv c(-1)^{(d-1)/2}\bmod8$ by recurrence. If $j=1$ then $u$ has at least two distinct prime factors by $r>2$, so the product is 1. For $j\ge2$ the residues are constant in $d$, by $X_{2i}=2X_i^2-(-1)^i$. This proves the assertion, hence $q\equiv1\bmod8$.

Take $1\le k<r$ prime to $q$. Pair terms **before** taking any symbols:

$$
B_m=\prod_{i\mid r} R_i^{\mu(r/i)},\qquad
R_i=U_{i q^b}/U_{i q^{b-1}} .
$$

For each $i$ put $h=\gcd(i,k)$, $a=i q^{b-1}/h$ and $l=k/h$. Then $V_j=U_{hj}/U_h$ satisfies the local recurrence with $C=X_h$ odd and $D=(-1)^h$. Since $\gcd(qa,l)=1$, equation (1) gives the symbol of $R_i$ modulo $o(V_l)$. Modulo $o(U_h)$ the two roots raised to $h$ both reduce to $X_h$. The geometric sum for $R_i$ therefore gives $q X_h^{a(q-1)}$ there. This is a unit since $q\nmid U_k$ and $X_h^2-(c^2+1)U_h^2=(-1)^h$. As $U_k=U_h V_l$ we have proved

$$
\left(\frac{R_i}{o(U_k)}\right)=
\left(\frac{q}{o(U_h)}\right)
\begin{cases}1&h\text{ odd},\\
\left(\frac{q}{o(l)}\right)&h\text{ even}.
\end{cases} \tag{2}
$$

The crucial point is that this is a nonzero sign depending on $i$ only through $h$. Choose any prime $t\mid r$ with $v_t(k)<v_t(r)$, possible since $k<r$. Pair the nonzero Möbius terms at $t$-adic exponents $v_t(r)$ and $v_t(r)-1$. Their gcds with $k$ agree, so all signs cancel. This argument allows $t=2$.

Consequently $(B_m/o(U_k))=1$. Since $qB_m$ is a square and $q\equiv1\bmod8$, reciprocity gives $(U_k/q)=1$. In fact this holds for all $1\le k<r$: if $q\mid k$ replace $k$ in the argument by $k+2r$. This has the same gcds with divisors of $r$, and $U_{k+2r}/U_k=\beta^{2r}$ modulo $q$, a square since $\beta^r=\alpha^r$ lies in the base field.

## 3. From the symbols to a size bound

For any $c$ above the $r-1$ ratios $U_{j+1}/U_j$ for $1\le j<r$ in $\mathbb F_q$ have nonzero square pairwise differences. Indeed for $i<j$ the cross product $U_{i+1}U_j-U_iU_{j+1}$ equals $(-1)^i U_{j-i}$ by the recurrence. Thus they form a clique in the Paley graph, whose edges join residues with nonzero square difference. The prime-field clique bound of Hanson and Petridis gives $q\ge 2(r-1)(r-2)+1$ even for nonsplit roots. For completeness, for a clique of size $n=r-1$, the elementary matrix argument in the [pair note](pell-pair-powers.md#3-the-remaining-square-class-via-a-finite-field) gives $n-1\le\sqrt q$. Choose weights $a_h$ on the clique with moments $\sum a_h h^j$ zero for $0\le j<n-1$ and one at $n-1$, by Vandermonde inversion. The polynomial

$$
\sum_h a_h(X-h)^{(q-1)/2+n-1}-(-1)^{n-1}
$$

has degree $(q-1)/2$ since the starting exponent is below $q$. At every clique point its value and derivatives through order $n-2$ vanish by the moments, using the square differences. Counting roots proves the bound.

For split roots we obtain the stronger bound in the opening statement. This includes Pell since $q\equiv1\bmod8$. Let $H=\langle\rho\rangle$ and write $\chi$ for the quadratic character. All elements of $H$ are squares since $\rho=-\alpha^2$.

* For odd $r$ use odd representatives of the nonzero index classes modulo $r$. The proof of (2) works for each such representative coprime to $q$, chosen by the Chinese remainder theorem. As $U_k=\beta^{k-1}(\rho^k-1)/(\rho-1)$, all nonzero differences within $H$ have one sign $\sigma=\chi(\rho-1)$. Also all sums have character 1 by $(u^2-1)/(u-1)=u+1$ for $1\ne u\in H$ and $\chi(2)=1$. Take $K=H\cup(-H)$.
* For even $r$ use $K=H$. For $1\le k<r$ we have $\chi(\rho^k-1)=\chi(\rho-1)\chi(\beta)^{k-1}$.

In either case $K$ is a cyclic group of size $s$ consisting of squares. For distinct $u,h\in K$ we have $\chi(u-h)=\sigma w(u)w(h)$ with $w$ trivial or $w(u)=u^{s/2}$. In the odd case set $w=1$ on $H$ and $w=\sigma$ on $-H$. In the even case set $w(\rho)=\chi(\beta)$ and $\sigma=\chi(\rho-1)\chi(\beta)$. Now use the [signed polynomial argument](pell-pair-powers.md#appendix-a-stronger-polynomial-bound) there with group size $s$ in place of $2r$. The exponent $(q-1)/2+s-2$ is below $q$ since $2s\mid q-1$. The polynomial has degree at most $(q-1)/2+s/2-1$ and multiplicity at least $s-2$ at all $s$ points. This gives $q\ge2s^2-5s+3$.

The polynomial method is due to Hanson and Petridis, *Refined Estimates Concerning Sumsets Contained in the Roots of Unity*, Proc. London Math. Soc. 122 (2021), 353–358. The arithmetic reduction above is the part to review separately.

## 4. A counting consequence and finite checks

For Pell, among $m\le X$ there are $O(X^{2/3}/\log X)$ indices with $qL_m$ square for some odd $q\mid m$. Indeed $q\gg r^2$ implies $r\ll X^{1/3}$. At each $r$ there are $O(r/\log r)$ possible $q$ by $q\mid P_r$ and $\log P_r=O(r)$. There are at most $\log X/\log q$ choices of $b$. For $r>X^{1/6}$ this is bounded and summing gives the result. Smaller $r$ cost $O(X^{1/3}\log X)$ even with the trivial exponent bound. This only counts the extra square class. It leaves the ordinary square problem open.

Run the [checker](paley-rank.py) with Python 3.10 or later and assertions enabled. It checks 9,504 instances of (1), 13,296 full-factor symbols and 1,141 signed groups including 592 with nonconstant weights. There are two illustrative survivors of the symbol test.

| $r$ | $q$ | A prime ruling out $qL_{rq^b}$ square for every $b\ge1$ |
|---|---|---|
| 35 | 1800193921 | 67 |
| 41 | 1746860020068409 | 31 |

Both $r$ are squarefree. At the indicated prime $\ell$ the checker verifies a Pell period $T$, cycles $q^{b-1}\bmod T$ back to 1, and checks the character of $q\prod_{i\mid r}P_{i q^{b-1}}P_{i q^b}$ is negative at every step. This is the same character as for $qL_{rq^b}$ since all factors are nonzero there. These are examples of complementary tests, already within the [small-multiplier computation](pell-result.md).
