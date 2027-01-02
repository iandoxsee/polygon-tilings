# Counting simultaneous square lifts by a determinant

[Split conditions](blocks31.md) · [Earlier box sieve](box-sieve.md) · [Angular bound](geometry31.md)

**Paper theorem.** Use the admissible integer pairs of the preceding round with $n>30$ and $|P|\le 2H$, $|Q|\le H^2$, $H\ge2$. Set $d=\varphi(n)/2$. The following exponents $\gamma$ give bounds for the number of pairs **failing** the odd-multiplicity rule at this index.

| Condition from the three character tests | Even $d$ | Odd $d$ |
|---|---:|---:|
| Test 1 or test 2 | $1/2$ | $1$ |
| Test 3 | $1/4$ | $1/4$ |
| All three | $1/16$ | $1/8$ |

The bound in each entry is
$$
 \ll n^{1+o(1)}(H^\gamma+\log(2n))\log(2nH).                 \tag{1}
$$
The $n^{o(1)}$ allows the choices of square classes over primes dividing $2n$. The implied constants are absolute. For each fixed class and choice of twists, omit this factor. Without any condition a bound for the full box is
$$
 \ll n H(H+\log(2nH))\log(2nH).                             \tag{2}
$$

These are uniform upper bounds without ABC. They exploit the small coordinates of the **same** rational point satisfying multiple square conditions. In particular, fixing four blocks and even $d$ replaces the height power $1/2$ from a single equation on a conic by $1/16$. These estimates allow isolated failures. They can be vacuous at small heights compared to the index.

## Step 1. Split into low-degree conditions with controlled reduction

Write $\zeta=e^{2\pi i/n}$, $w^2=\zeta$ with $w=e^{\pi i/n}$, $s=2+\zeta+\zeta^{-1}$, and
$$
 F(X,Y)=\prod_{i=1}^d(X-s_i Y)
$$
over the conjugates of $s$. This is integral. By the [exact layer](signed-lift.md) a failure implies that $F(P^2,Q)$ has even valuation away from primes dividing $2n$. Call these outside primes good. The $s_i$ remain distinct at every good prime, and avoid $0,4$, because $\zeta$ retains its order and traces agree only on inverse pairs.

For tests 1 and 2 use the following two homogeneous substitutions. The letters $a,b$ denote positive squarefree integers supported on primes of $2n$. All variables are integral.

| Test | Coordinates | Polynomial | One choice of root over $s$ |
|---|---|---|---|
| 1, $\Delta=-aR^2$ | $(P,R)$ | $F(4P^2,P^2+aR^2)$ | $P/R=\sqrt{-a}(\zeta+1)/(\zeta-1)$ |
| 2, $Q=bq^2$ | $(P,q)$ | $F(P^2,bq^2)$ | $P/q=\sqrt b(w+w^{-1})$ |

In row 1 the extra scalar on the layer is $4^d$, and $\gcd(P,R)\mid2$. In row 2 the coordinates are coprime. Divide out any common factor, still retaining even valuations at good primes. Both choices of root are in $K=\mathbb Q(\zeta)^+$ by the conductor conditions. Indeed the first is real and lies in $\mathbb Q(\zeta)$. For the second, if $n$ is odd then $w\in\mathbb Q(\zeta)$. If $n$ is even the involution fixing $\zeta$ changes signs on both factors. Squaring the root recovers $s$ by a fractional linear map. Hence the two signs give distinct Galois orbits of size $d$ each, with all $2d$ roots distinct in good reduction.

For test 3, write
$$
 Q=\epsilon a q^2,\quad \Delta=-\epsilon bR^2,\qquad
 P^2=\epsilon(4a q^2-bR^2),\qquad \epsilon\in\{1,-1\}.
$$
Here $ab$ is squarefree by $\gcd(Q,\Delta)=1$, and supported on primes of $2n$. Work on this smooth conic with primitive coordinates $(P,R,q)$. Above each $s_i$ the four points are given by independent signs on
$$
 (P/q,R/q)=
 \left(\sqrt{\epsilon a}(w+w^{-1}),
 \frac{\sqrt{-ab}}b(w-w^{-1})\right)
$$
and the conjugate formulas. The second entry belongs to $K$ by the same conductor and conjugation argument. Its square recovers $s$. Splitting by the two orbits of that entry gives two rational sets of size $2d$. If all three tests hold, then $\epsilon=1$ and also the first entry belongs to $K$. There are four rational sets of size $d$ each. Distinctness persists at every good prime. In particular the conic projection onto $R/q$ has no ramification at these roots since $P/q\ne0$ there, also in good reduction.

Use a homogeneous parametrization $\Psi(u,v)$ of degree $e=1$ in the line cases (identity map) or $e=2$ for the conic. We give the details of height control for $e=2$ because an arbitrary large change of coordinates here would lose the claimed exponent.

If the conic has no rational point there is nothing to count. Otherwise Cassels's small-zero theorem for integral ternary quadratic forms gives a primitive base point of size $n^{O(1)}$ since all coefficients are $O(n)$. This application uses J. W. S. Cassels, *Bounds for the least solutions of homogeneous quadratic equations*, Proc. Cambridge Philos. Soc. 51 (1955), 262–264. Complete the vector as the last column of a unimodular matrix with entries of size $n^{O(1)}$ by two applications of Bézout. The new equation is $J(X,Y)+Z L(X,Y)=0$, with $J$ binary quadratic and $L$ linear. Take
$$
 (X,Y,Z)=(u L(u,v),v L(u,v),-J(u,v))
$$
and undo the coordinate change. This map is an invertible linear transformation of $(u^2,uv,v^2)$ at each good prime and over $\mathbb Q$. Indeed $L$ is nonzero and $L\nmid J$ by smoothness, so the three quadratics form a basis. In particular each point is parametrized uniquely in projective coordinates. For coprime integers $u,v$, write
$$
 \Psi(u,v)=\rho z
$$
with $z$ the primitive integral coordinate vector. The nonzero integer $\rho$ divides the determinant $D$ of the transformation by the adjugate identity and the primitivity of $(u^2,uv,v^2)$. Use $D=1$ on the line. Thus $D$ has size $n^{O(1)}$ and support only at bad primes. In every case $\|z\|_\infty\ll H$. We do not need a height bound on $u,v$.

Pull back the displayed layer (on the conic use $F(P^2,\epsilon a q^2)$) by $\Psi$. The rational sets of roots just constructed give $r=2$ or $4$ primitive integral binary factors $f_i(u,v)$ of common degree $m=2de/r$. They need not be irreducible. Their product agrees with the pullback up to a constant supported on bad primes. Indeed in every good reduction the pullback is a nonzero form of full homogeneous degree with exactly $rm$ distinct geometric zeros, by the preceding description. Gauss's lemma now gives the assertion on the constant and shows that the forms have simple pairwise disjoint zero sets modulo all good primes.

The coefficients of each $f_i$ have size $n^{O(d)}$. The full pullback has this bound from the explicit formulas, $0<s_i<4$ and the size of the parametrization. For a primitive integral factor dehomogenize, apply the multiplicativity of Mahler measure, its lower bound one for nonzero integer polynomials and its upper bound by the sum of absolute coefficients, then bound coefficients by $2^{rm}$ times the measure. This works also for a root at infinity.

At a failure each good prime divides at most one $f_i(u,v)$, to an even exponent, since $\rho$ is supported on bad primes. Consequently we can write simultaneously
$$
 f_i(u,v)=c_i y_i^2,qquad c_i\text{ signed squarefree supported on }2n.       \tag{3}
$$
All the choices of $a,b,\epsilon,c_i$ cost at most $2^{O(1+\omega(2n))}=n^{o(1)}$. Signs of coordinates cost bounded factors. Each projective point gives at most a bounded number of original pairs, by primitivity and the common factor bound in row 1.

## Step 2. The determinant for simultaneous square conditions

Fix the choices in (3). Let $\mathcal S$ consist of the subsets $S$ of the $r$ factors for which $m|S|$ is even, and set $h=|\mathcal S|$. Thus $h=2^r$ if $m$ is even and $2^{r-1}$ otherwise. This parity constraint is essential since rescaling projective coordinates by a nonsquare can flip all odd-degree square classes at once.

Set $k_S=\lceil m|S|/(2e)\rceil$ and $j_S=e k_S-m|S|/2\in\{0,1\}$. Take $M=\lceil 20d\log(2nH)\rceil$. For each $S$ use columns indexed by a basis $B$ of degree $M-k_S$ forms in the coordinates of $z$ modulo its equation. Take monomials on the line, and on the diagonal conic take monomials of $P$-degree at most one. Their pullbacks span all binary forms of degree $e(M-k_S)$ by the basis property of $\Psi$. The matrix entries at a chosen point are
$$
 D^{k_S}\rho^{-k_S}u^{j_S}\left(\prod_{i\in S} y_i\right) B(z).       \tag{4}
$$
These are integral, independent of any denominator estimate. Their sizes are at most $n^{O(d)}(C H)^M$ for an absolute $C$. Indeed $\max(|u|,|v|)^e\le n^{O(1)}|\rho|\,\|z\|_\infty$ by the inverse parametrization matrix. The first powers of $u$ and the $y_i$ in (4) together have total homogeneous weight $e k_S$, which cancels the power of $\rho$. The column count is
$$
 N=\sum_{S\in\mathcal S}(e(M-k_S)+1)=heM+O(d).
$$

Choose an odd prime $p\nmid 2n$ of size
$$
 C_0 H^{2/(he)} < p \ll H^{2/(he)}+\log(2n)
$$
with $C_0$ a sufficiently large absolute constant. Such a prime exists by the Chebyshev prime estimates applied up to a large constant times the upper scale, since the primes of $2n$ cost at most $\log(2n)$ in logarithmic weight.

Partition the points by $(u:v)\bmod p$. In a chart with $v$ a unit write $x=u/v$ and choose $\nu$ representing the square class of $v$ in $\mathbb Z_p^\times$. Choose a square root of $\nu/v$ and put $Y_i=y_i(\nu/v)^{m/2}$. Then
$$
 c_i Y_i^2=\nu^m f_i(x,1).
$$
Partition further by $\nu$ and the residues of all $Y_i$. This gives at most $2^{r+1}(p+1)$ classes. Use the other chart with $u$ a unit at infinity.

In each class all columns after a common row scaling by a $p$-adic unit are integral power series in one parameter ranging in $p\mathbb Z_p$. In detail, scale the row by $(\rho/v^e)^M$. Formula (4) becomes
$$
 D^{k_S}\nu^{-m|S|/2} x^{j_S}\left(\prod_{i\in S} Y_i\right) B(\Psi(x,1)).
$$
The other chart uses $1$ for the factor $x^{j_S}$. If no $Y_i$ vanishes modulo $p$, use $x-x_0$ as parameter about any point of the class. Otherwise exactly one $Y_i$ vanishes modulo $p$ and the corresponding $f_i$ has simple reduction there. Use $Y_i-Y_{i,0}$ as parameter and solve first for $x$, then for all remaining coordinates. In either case the relevant derivatives are units. The integral power series follow by recursive coefficient comparison and Hensel uniqueness in the given residues.

Each $N$ by $N$ minor within the class is divisible by $p^{N(N-1)/2}$. Expand the column series modulo arbitrarily high powers of $p$. Repeated parameter exponents give zero determinants, and distinct exponents sum to at least $0+1+\cdots+(N-1)$. The original minor is an integer of absolute value at most
$$
 N!\,n^{O(dN)}(C H)^{MN}.
$$
For the stated $C_0$ this is smaller than the divisibility bound. Indeed the logarithm divided by $N(N-1)/2$ is at most $(2/(he))\log H+O(1)$ by the choice of $M$. All such minors vanish.

If there are at least $N$ points, take a nonzero rational dependence of columns. Multiply each row by $\rho^M$ to recover a sum of the expressions
$$
 D^{k_S} u^{j_S}\left(\prod_{i\in S} y_i\right) B(\Psi(u,v)).
$$
At least one binary coefficient of a product of the $y_i$ is nonzero by the basis property. The square classes of the $f_i/c_i$ are independent over $\overline{\mathbb Q}(u/v)$ after dehomogenization by the simple disjoint zeros (each has a finite zero). Thus the product of the relation over all $2^r$ sign choices is a **nonzero** homogeneous binary form of degree $2^r e M$. It vanishes at all the parameters of this class. Hence even this class contributes $O(M)$ points, also true when it contains fewer than $N$. Summing proves (1) with $\gamma=2/(he)$.

## Step 3. No splitting assumption

Fix $P\ne0$. A failure implies $F(P^2,Q)=c y^2$ with $c$ among at most four signed corrections from [the signed layer](signed-lift.md). As a univariate polynomial in $Q$ this has degree $d$ with distinct roots modulo any prime $p\nmid 2nP$. Use $M$ as above and columns
$$
 Q^j\ (0\le j\le M),\qquad y Q^j\ (0\le j\le M-\lceil d/2\rceil).
$$
Their total logarithmic size, summing the maximum logarithm in each column with a floor of zero, is at most
$$
 (2M^2+O(dM))\log H + O(dM),
$$
since $|Q|\le H^2$ and $|y|\le(8H^2)^{d/2}$. There are $N=2M+O(d)$ columns. Choose $p>C_1H$ with $p\ll H+\log(2nH)$ outside $2nP$ by the same prime estimate. The one-parameter argument at each of at most $2p$ residue pairs $(Q,y)$ gives determinant divisibility as before. The logarithmic upper bound including $\log(N!)$, divided by $N(N-1)/2$, is at most $\log H+O(1)$. Thus each class has $O(M)$ points by multiplying a relation by its sign conjugate. Summing over $P$ proves (2).

## Meaning and limits

For example (2) gives $O(X^2H(H+\log(2XH))\log(2XH))$ pairs failing even once at $30<n\le X$. In particular the fraction in the full box tends to zero for $X\le H^{1/2-\delta}$ with any fixed $\delta>0$, since there are $\gg H^3$ admissible pairs by elementary coprime counting. The stronger split estimates instead use simultaneous equations. Neither argument excludes a single exceptional rational point. The determinant controls how many points can share a residue class, so an isolated point has no reason to produce a contradiction. No Lean formalization of the determinant argument is claimed.

## Barrier to a simultaneous local contradiction

Fix any $n>30$ and positive squarefree $b$ satisfying test 2 with $Q=bq^2$. This includes $b=1$ at every odd index. In row 2 the two integral binary factors $f_1,f_2$ can be taken **monic** in $P$, since their product $F(P^2,bq^2)$ is monic. In particular $f_i(1,0)=1$.

Fix any real $t>2\sqrt b$, any $0<\delta<1$, and any finite set of primes. There exist arbitrarily large admissible pairs with $P/q\to t$ and positive discriminant such that

* the correction $g=\gcd(n,|F(P^2,Q)|)$ is one,
* both $f_i(P,q)$ are positive and squares of units in $\mathbb Z_p$ simultaneously at every prescribed prime and **every** prime $p\le(1-\delta)\log H$, for $H=\max(P,\sqrt Q)$.

To prove this, let $Y$ tend to infinity, taking it larger than all the prescribed primes. Put
$$
 M=8bn\prod_{p\le Y}p,\qquad K=2^{\lceil\sqrt Y\rceil},\qquad
 q=MK,\qquad P=1+M\lfloor tK\rfloor .
$$
All primes of $Q$ divide $M$, so $\gcd(P,Q)=1$. The ratio tends to $t$ and the discriminant is positive for large $Y$. All roots of the monic factors in $P/q$ lie in $(-2\sqrt b,2\sqrt b)$, giving positivity. Both values are $1\bmod M$, which gives the correction and the square assertions by Hensel at odd primes and the unit criterion modulo eight at two. Finally $\log H=(1+o(1))Y$ by the prime number theorem.

Thus even the untwisted equations have no obstruction of this specified local kind throughout the open real-root range in the sense of dense limiting ratios. The construction concerns local squareness. A global square and a contradiction involving primes selected from the actual factors are separate questions.
