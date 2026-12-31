# All the last prime digits act together

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively. This is a written argument with exact finite checks. It uses the centered-sum identities in [the unrestricted paper, §4](../../fibonacci/unrestricted.md), the [quarter comparison, §§2–3](../even/all-odd.md), and the signed path and logarithmic eta argument in [Even indices, §3](../even-indices.md#paths-allowing-both-orientations). It is not a Lean theorem.

The question is whether a signal seen at each repeated prime separately can disappear when we require it to vary in **every** prime coordinate simultaneously. We pass from affine residues to projective lines. A four-term identity transfers the supposed disappearance to a different function. A product of modular functions would then have a modular square root. Its first coefficient at infinity rules this out.

## 1. Statement and connection with repeated primes

Let $K$ be odd, squarefree, with at least two distinct primes. Use bits throughout except when explicitly taking signed sums or working in characteristic zero. Put
$$
 Q_K(x)=[K/4<|x|_K],\qquad
 D_K(t)=\sum_{K/4<z<K/2,\ (z,K)=1} Q_K(tz),
$$
where $|x|_K$ is least absolute residue magnitude. Then
$$
            \prod_{p\mid K}(1+\tau_{K/p})D_K\ne0,
       \qquad (\tau_b f)(t)=f(t+b).                             \tag{1}
$$
Products indexed by $p$ run over primes. Equivalently the additive Fourier transform over an algebraic closure of the binary field is nonzero at some frequency coprime to $K$. Indeed $K$ is odd, so the transform is invertible, and $1+\tau_{K/p}$ kills exactly the frequencies divisible by $p$.

In [Last kernel](last-kernel.md) take $N$ with radical $K$ and every prime repeated, $W=N/K$, so $K\mid W$. For units $x$ modulo $N$ let $F(x)$ be the sum of $\lfloor xj/N\rfloor$ over the units $N/4<j<N/2$, using odd lifts. Write $G(x)=F(2x)+F(x)$. For **every** $t$ modulo $K$, using an even lift,
$$
                    G(1+tW)+G(1-tW)=D_K(t).                 \tag{2}
$$
Indeed at $1\pm tW$ the floor pair gives the bit $|tj|_K>j/W$. On the pair $\pm z\bmod K$ of units, put $k=|tz|_K$. Only $k>K/4$ contributes. The count of positions $N/4<j<kW$ in this pair has parity $[|z|_K<K/4]$, by complete periods and reflection. At $2(1\pm tW)$ the change to odd lifts cancels. Write $k'=|2tz|_K$. The pair counts positions $(K-k')W/2<j<N/2$, hence $k'$ half blocks of length $W/2$. Each contains an odd number of positions in the pair since $W/K$ is odd. There is no contribution when $k'=0$. Since $k'\bmod2=Q_K(tz)$, the two answers together give (2). The crossing endpoints involving $W$ are never units. No invertibility of $t$ was used.

The map $t\mapsto 1+tW$ identifies the additive group modulo $K$ with the product of the last order-$p$ kernels on units modulo $N$, since $N\mid W^2$. The sum of the functions missing at least one coordinate is stable under negation of $t$. Thus (1) and (2) show that the restriction of $G$ itself has a full frequency.

## 2. From affine residues to projective lines

Call a function on a product of sets **old** if it is a sum of functions each independent of at least one coordinate. A zero left side in (1) is precisely oldness on $\prod_{p\mid K}\mathbb F_p$, by the same Fourier decomposition. Equivalently one can expand using the commuting projections onto constants in the individual coordinates, given by summing over each coordinate of odd size.

Write $A(x)=\{x\}-1/2$ away from integers and zero at integers. Put
$$
 D_v^*(c,e)=v\sum_{i\bmod v}A(ci/v)A(ei/v),\quad
 T(c,e)=\sum_{v\mid K}\mu(K/v)D_v^*(c,e),\quad
 j(c,e)=\frac{T(c,e)-T(c,2e)}2\bmod2 .
$$
The star distinguishes this Dedekind sum from $D_K(t)$. A pair is primitive modulo $K$ if $\gcd(c,e,K)=1$. By [the unrestricted paper, §4, equations (2)–(4)](../../fibonacci/unrestricted.md), $j$ is integral at two on primitive pairs and is a function on $\mathcal P=\prod_{p\mid K}\mathbb P^1(\mathbb F_p)$, by simultaneous unit scaling. We use
$$
 j(e,c)=j(2c,e),\qquad
 j(c,e)+j(e,c)=j(c-e,e)+j(c-e,c).                         \tag{3}
$$
Put $J(c,e)=j(c,e)+j(e,c)$. On the affine chart,
$$
                       J(t,1)=D_K(t).                       \tag{4}
$$
In fact the [comparison immediately before (B)](../even/all-odd.md#2-convert-a-to-a-relation-on-pairs) gives the change of the upper-quarter floor sum at $2t$ under the multiplier $K+2$ as $j(2t,1)+j(t,1)$. This uses the integral identity before inserting any failure assumption. The floor change at each position $z$ is $\lfloor4tz/K\rfloor-\lfloor2tz/K\rfloor=Q_K(tz)\bmod2$. At $t=0$ both sides vanish.

The value at infinity in **each** coordinate is the sum of the finite values there. To see this first note the affine identity
$$
             \sum_{i=0}^{p-1} D_K(t+iK/p)=D_K(pt).             \tag{5}
$$
Indeed $Q_K(y)=\lfloor4y/K\rfloor-\lfloor2y/K\rfloor\bmod2$. For a unit position $z$, multiplication by $z$ permutes the lifts. In summing the two floors over the lifts, the corrections differ by $(4-2)(p-1)/2$, which is even.

For a projective tuple let $B$ be the product of primes where the coordinate is infinity. Let $t$ be its affine residue with those slots replaced by zero. The factor move (4) of [the unrestricted paper](../../fibonacci/unrestricted.md) gives
$$
                         J(c,e)=D_K(Bt).
$$
Indeed choose the representative with $e$ divisible exactly once at those primes, move them all to zeros of the first entry of $j$, then divide by $e/B$ on the remaining slots. The same computation applies to $j(2c,e)$. Thus (5) proves the assertion even in the presence of other infinite slots.

Extend affine functions linearly by putting the sum of the finite values at each infinity. A function missing a coordinate still misses it, since the corresponding finite line has odd size. Consequently, if (1) fails, $J$ is old on $\mathcal P$.

In the quotient by old functions, (3) now says that $j$ is invariant both under interchange and under $(x,y)\mapsto(x,y+x)$, the latter by setting $x=c-e,\ y=e$. The old subspace is preserved by each coordinatewise projective transformation. These two invariances give all upper and lower elementary shears, independently at every prime by CRT. But the quotient is
$$
 \bigotimes_{p\mid K}\big(\mathbb F_2^{\mathbb P^1(\mathbb F_p)}/
                           \langle \boldsymbol1\rangle\big).
$$
Each individual factor has zero invariants under its two shears. A fixed class would have a representative changed by a constant under each shear, and that constant must vanish because the shear has odd order. The two shears act transitively together. Expanding in a basis of the remaining factors proves the assertion for the tensor product. Thus **$j$ itself must be old**.

## 3. Apply one shear per prime to a path

Let $\eta$ be the Dedekind eta function. For $v\mid K$ set
$$
 w_v=v\mu(K/v)-[v=1]\varphi(K),\quad
 f(z)=\prod_{v\mid K}\eta(vz)^{w_v},\qquad H(z)=f(z)/f(z/2).
$$
The correction makes $\sum w_v=0$ without affecting $T$. In the notation of [Even indices, §3](../even-indices.md#paths-allowing-both-orientations) we have
$$
 \Omega(c,e)=\sum_{v\mid K}w_vD_v^*(c,e)/v=T(c,e),\qquad
 C(x)=\sum_{v\mid K}\frac{w_v\gcd(x,v)^2}{12v}
     =\frac{[K\mid x]\prod_{p\mid K}(p^2-1)-\varphi(K)}{12}.
$$
We recall the signed path rule there. It uses only the zero sum of the weights and divisibility of the level by the eta arguments. For $\gamma\in\Gamma(K)$ take an oriented Farey path from $\infty=(1,0)$ to $\gamma\infty$, with virtual neighbors $u=(0,1)$ and $\gamma u$. Write its columns as $u_i=(a_i,c_i)$, $\sigma_i=\det(u_{i-1},u_i)=\pm1$ and $b_i u_i=\sigma_i u_{i-1}+\sigma_{i+1}u_{i+1}$. The change in the canonical logarithm of $f$ equals $-\pi i$ times the cost
$$
 \sum_{\text{actual edges}}\sigma_i T(c_{i-1},c_i)
       -\sum_{\text{actual vertices}}b_i C(c_i),
$$
including both endpoints in the second sum. The cost belongs to $\frac1{12}\mathbb Z$ by its Rademacher expression.

Take $\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\Gamma(2K)$. Connect $\infty$ to $u$, then $u$ to $\gamma u$ by a nonempty path, then $\gamma u$ to $\gamma\infty$. A backtrack may be used. Insert the sum column between any two odd numerators. Adjacent numerators now alternate parity, as determinants forbid adjacent even numerators. Halve all fractions in lowest terms, including the virtual neighbors. This halves the numerator if even, and otherwise doubles the denominator. Consecutive determinants are unchanged. The resulting path computes the logarithmic change of $f$ under $\gamma'=\left(\begin{smallmatrix}a&b/2\\2c&d\end{smallmatrix}\right)\in\Gamma(K)$, since the terminal columns are $\gamma'u,\gamma'\infty$. Thus the cost difference, original minus halved, computes the change for $H$. On each edge the difference is twice the signed defining expression for $j$, with the doubled denominator in second position by symmetry of $T$.

For each subset $A$ of the primes dividing $K$ put
$$
 r_A=\sum_{p\in A}4K/p,\qquad h_A=\begin{pmatrix}1&0\\r_A&1\end{pmatrix}.
$$
Use the preceding computation for $h_A\gamma h_A^{-1}\in\Gamma(2K)$ and denote its cost difference by $L_A$. Since $h_Au=u$, shear just the middle path by $h_A$ and attach the outer edges as before. Numerator parity stays fixed. The halved middle path is sheared by the same matrix with parameter $2r_A$. We claim that oldness of $j$ implies
$$
                  \sum_A(-1)^{|A|} L_A\in4\mathbb Z_{(2)}.       \tag{6}
$$
Here $\mathbb Z_{(2)}$ denotes rationals of odd denominator.

* For a middle edge, toggling $p$ changes only the $p$ coordinate of the primitive denominator pair modulo $K$. Each old summand therefore cancels in the mixed sum of $j$. This gives (6) for the edge differences. The outer edges have zero $T$ because one denominator is divisible by $K$.
* The term involving $[K\mid x]$ in $C$ is already a multiple of four in $\mathbb Z_{(2)}$, since two odd primes give $64\mid\prod(p^2-1)$. For the constant term, every interior coefficient $b_i$ of the middle path stays fixed. The coefficients at $\infty$ and its final image vanish by the virtual neighbors. The two junctions contribute only affine functions of $r_A$. At $u$ its next neighbor $(a',d')$ becomes $(a',d'+r_Aa')$, with $a'=\pm1$, so the coefficient there is $-a'(d'+r_Aa')$. At the other junction pull back by the inverse conjugated matrix. The preceding middle column is then $h_A$ times its original pullback by $\gamma^{-1}$, and the same affine dependence follows. The halved path works identically with parameter $2r_A$. Signed mixed sums kill affine functions exactly when at least two variables are differenced.

## 4. One surviving term at the cusp

The mixed sum in (6) belongs to $\frac1{12}\mathbb Z$. Multiplication by **three** therefore puts it in $4\mathbb Z$. It follows from the logarithmic transformation law that
$$
 B(z)=\exp\left(\frac32\sum_A(-1)^{|A|}\log H(h_Az)\right)
$$
is invariant on $\Gamma(2K)$. It is holomorphic on the upper half-plane and meromorphic at cusps, as seen by raising to the sixteenth power and using the modular discriminant $\Delta=\eta^{24}$ at rational transforms. The weights cancel in each transformed product.

Use $X=\exp(2\pi iz/(2K))$. For $r=r_A$ and $g=\gcd(v,r)$, the transformed eta arguments $vh_Az$ and $v(h_Az)/2$ have rates
$$
                         g^2/v,\qquad g^2/(2v),
$$
respectively, with rational shifts. Indeed take matrices with first columns $(v,r)$ or $(v,2r)$ and determinants $v$ or $2v$. Divide the column by $g$ (the same gcd because $v$ is odd), complete it to a unimodular matrix and strip this matrix off on the left. The remaining triangular map gives the displayed rates. The variable factors in the eta transformations cancel by zero weight. The Euler series thus have only roots of unity as twists and integral exponents of $X$ after removing leading constants and monomials.

Normalize $B$ by its leading scalar. Its Fourier coefficients now lie in a number field by the expansion of its square and the formal square root with leading coefficient one. The leading power of $X$ is integral by translation invariance. These coefficients have bounded denominators by the integral basis argument in [PS.tex](../../fibonacci/PS.tex) citing Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Theorem 3.52. In detail, multiply by $\Delta^k$ for sufficiently large $k$ to obtain a cusp form on the principal congruence subgroup. An integral Fourier basis has a full-rank minor on finitely many coefficients. Solving on that minor puts the coordinates in a number field, so a fixed denominator clears all coefficients. Division by $\Delta^k$ preserves this property by its integral inverse Euler product.

Remove also the leading power of $X$. The resulting series has constant one and integral square. The smallest rate $1/(2K)$ occurs only for the second argument with $v=K$ and $A$ the full set of primes, because $r_A$ is coprime to $K$ exactly then. Thus the coefficient of $X$ in the square is $\pm3K$ times a root of unity, a unit at every prime above two.

At such a prime the series itself must be integral. Otherwise choose the smallest positive scaling power of a uniformizer which makes it integral, possible by bounded denominators. Its reduction would be nonzero with square zero, impossible in a power series ring over a field. But the linear coefficient of the square of an integral series with constant one is divisible by two. This contradiction proves (1).

## 5. What this buys in the common quarter test

In the setup of [Last kernel](last-kernel.md), choose **any** set of at least two repeated primes of $m$, let $K$ be their product and let $N$ be the product of their full prime powers in $m$. Write $L$ for the set of primes in $S$ or dividing $m/N$. If the common quarter test vanishes identically, there is a **single** $\ell\in L$ such that for every $p\mid K$
$$
 v_p(\operatorname{ord}_{p^{v_p(N)}}\ell)\ \le\
 \max_{\substack{r\mid K,\ r\ \mathrm{prime}\\r\ne p}}
 v_p(\operatorname{ord}_{r}\ell).                            \tag{7}
$$
Here $\operatorname{ord}_d$ denotes multiplicative order modulo $d$. In particular if no selected prime divides another selected prime minus one, the same $\ell$ satisfies $\ell^{p-1}\equiv1\bmod p^{v_p(N)}$ at every selected prime.

Indeed projection to $N$ as in [Last kernel](last-kernel.md#project-onto-one-prime) gives constancy of $\prod_{\ell\in L}\delta_\ell G$ on units, with $\delta_\ell$ the binary difference under multiplication by $\ell$. That projection needs only $\gcd(N,m/N)=1$, and full prime powers ensure this. If (7) fails for a given $\ell$ at $p$, an appropriate power of $\ell$ generates precisely the last order-$p$ kernel, acting trivially on the other coordinates. To see this, raise $\ell$ to its order modulo $N$ divided by $p$. The other local orders divide this exponent, since lifting from $r$ to $r^{v_r(N)}$ introduces only factors $r$, and the $p$ coordinate now has order $p$.

Suppose every $\ell$ fails (7). Write $h_p=1+W K/p$ modulo $N$, a generator of the last kernel at $p$. For each $\ell$ choose a failing coordinate. Then $\delta_\ell$ divides the corresponding $\delta_{h_p}$ in the commuting translation algebra by a geometric sum. A sufficiently high power of $\prod_{p\mid K}\delta_{h_p}$ therefore kills $G$, allowing one additional factor to kill the constant. Restricting to $1+tW$ gives the same assertion for the product of additive differences. This contradicts the full frequency of $G$ in §1, which survives every positive power. This proves (7), including the case $L=\varnothing$ where vanishing is impossible.

This is a necessary condition for failure of a sign test. To deduce arithmetic conclusions one still needs the coefficient, root and index hypotheses under which [Common quarter](common-quarter.md) forces this test. A prime satisfying (7) does not imply a failure. No conclusion here covers a squarefree index without repeated primes.

## Exact finite checks

Run `python3 audit_mixed_digit.py` in this directory. The [script](audit_mixed_digit.py) tests (1), (5) and uniqueness of the least cusp rate for all 237 odd squarefree composite $K\le1001$. Through $K\le105$ it also checks 1,488 projective tuples by integer arithmetic on the scaled sawtooth sums, and 1,073 instances of (2) at $N=K^2$ including nonunits. These checks passed. They do not verify the analytic inputs or replace the proof.

