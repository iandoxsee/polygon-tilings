# A sign test in fields of growing degree

**Proof draft for review.** Use the hypotheses and notation of [the quartic argument](quartic-return.md). This note concerns its residual case $q\equiv-1\bmod24$. Choose any odd divisor $d\ge3$ of $q-1$, up to and including $(q-1)/2$. Suppose the sign matrix in §1 has binary rank $d$ and at least one of these holds.

* $PQ$ is even or $3\mid t$.
* $3$ is a $d$th power modulo $q$.
* There is a prime $r>3$ in $k=\operatorname{rad}(H)$ which is a $d$th power modulo $q$.

Then there is a witness for sufficiently large $q$ and $t\ge C\varphi(m)$ with $C$ sufficiently large. **The thresholds depend on $P,Q$ alone**, even when $d$ grows. For cube-full indices containing 3 the first alternative is automatic.

**A weaker class-group assumption.** Fix $B\ge0$. For sufficiently large $d$ one may replace the sign matrix condition by
$$
 |\operatorname{Cl}^+(L)[2]|\le d^B
$$
for the degree-$d$ subfield $L$ of $\mathbb Q(\zeta_q)$. The notation denotes narrow ideal classes whose squares are trivial. The thresholds may now depend on $B$ as well.

**Strongest form.** For each fixed $\epsilon>0$, §5 allows 2-rank up to $(1-\epsilon)d$ instead, with thresholds depending on $P,Q,\epsilon$. At cube-full indices even $d-3\log_2d$ suffices for large $d$. The dyadic alternatives above are retained.

**Idea.** The matrix certifies odd narrow class number. Then ratios of the $d$ pieces have square roots with local signs. In fixed odd degree a sum of signs cannot vanish. In growing degree, use the pairwise products of the signs. There are about $d^2$ vectors in only $O(d)$ coordinates. Two must correlate by at least a constant times $1/\sqrt d$, giving a square involving at most four pieces. This precisely compensates for the smaller polynomial degree in the height argument.

![Two sign matrices for the degree-five test.](odd-return.svg)

## 1. A sign matrix from floor functions

Put $J=(\mathbb F_q^\times)^d$. Choose $u$ generating the quotient and let $I_i=u^iJ$ for $0\le i<d$. For $1\le j<d$ choose odd positive $a_j\equiv u^j\pmod q$. The first row consists of ones. The other rows are
$$
 M_{ji}=\sum_{h\in I_i,\ 0<h<q/2}\left\lfloor a_jh/q\right\rfloor\bmod2.
$$

Let $L=\mathbb Q(\zeta_q)^J$. The rows are the sign bits of $-1$ and the units
$$
 e_j=N_{\mathbb Q(\zeta_q)^+/L}
 \left(\zeta_q^{(1-a_j)/2}\frac{1-\zeta_q^{a_j}}{1-\zeta_q}\right).
$$
Indeed at embedding $h$ the inner unit is $\sin(\pi a_j h/q)/\sin(\pi h/q)$ as in the [comparison argument](comparison.md). Full rank says these units realize every signature. Their subgroup has odd index in the unit group, since the latter modulo squares has order $2^d$ by Dirichlet's unit theorem.

For clarity, this index equals the ordinary class number $h_L$. Here are details using the standard analytic class number formula. Put
$$
 b_i=\sum_{h\in I_i}\log|1-\zeta_q^h|.
$$
Then $\log|\sigma^i e_j|=(b_{i+j}-b_i)/2$ where $\sigma$ acts by $u$. The absolute determinant obtained by dropping one embedding is
$$
 2^{1-d}\prod_{\chi\ne1}\left|
 \sum_{h=1}^{q-1}\chi(h)\log|1-\zeta_q^h|
 \right|,
$$
where the characters run over nontrivial characters of the quotient. Indeed the differences of standard basis vectors $v_j-v_0$ form an integral basis of the sum-zero lattice. On this lattice the matrix $(b_{i+j})$ acts by a circulant matrix and a permutation. Fourier diagonalization gives the product. Deleting a coordinate identifies the lattice with $\mathbb Z^{d-1}$.

Each character is primitive and even of conductor $q$. The absolute value is $\sqrt q|L(1,\overline\chi)|$ by expanding $\log|1-r\zeta_q^h|$ for $r<1$, summing by the Gauss sum formula and taking $r\uparrow1$. The discriminant of $L$ is $q^{d-1}$ by total tame ramification at $q$ alone. The factorization of the Dedekind zeta function into Dirichlet $L$-functions and the analytic class number formula thus give the displayed determinant as $h_L R_L$ with $R_L$ the regulator. Since $-1$ is included, the determinant divided by $R_L$ is exactly the unit index. Hence $h_L$ is odd. Full signatures also identify the narrow and ordinary class groups.

## 2. How many square classes?

Use the [coset construction, §§2 and 7](aligned.md), with $q$ as its moving prime and $d$ in place of its field degree. Thus $z=(\beta/\alpha)^t$ and $D_i=\alpha^{tD_*}F_i(z)$ for pieces $F_i$ of degree $D_*=\varphi(m)/d$. Under failure all finite valuations of $D_i/D_j$ are even, by disjointness off $q$ and cancellation at the unique prime above $q$.

At dyadic places every ratio is a unit square modulo four. For this step in §§2 and 7 of the cited note we must avoid presuming odd narrow class number. Write $G_I(X)=\prod_{h\in I}(1-\zeta_q^h X)$. The ratios of the $G_I(1)$ are squares in $L$ directly, since $G_{I_i}(1)/G_{I_0}(1)=e_i^2$ by the paired factors in §1. The same holds for $G_I(-1)=G_{2I}(1)/G_I(1)$ and for ratios of $F_i(1)=\prod_{b\mid k}G_{bI_i}(1)^{\mu(k/b)}$. For odd $P,Q$ and $3\nmid t$ the other reference values in §7 at primitive third or sixth roots are independent of $I$ when $3\in J$ by the computation there. If instead $r\in J$ for a prime $r>3$ in $k$, pair the divisors $b,br$ in that same formula. This verifies the dyadic assertion in all the stated cases.

Adjoining the square root of any product of ratios therefore gives a split or quadratic extension unramified at all finite places. By class field theory these extensions correspond to quadratic characters of the narrow class group, so the number of square classes generated by the ratios is at most $|\operatorname{Cl}^+(L)[2]|$. In particular there is just one class under the matrix hypothesis.

## 3. A short product with biased signs

Take $K=L\mathbb Q(\alpha)$. At the small places $v$ for $z$, write $f_i=\sqrt{F_i}$ for the convergent branch at zero with constant term one. Normalize the weights $w_v$ of [the previous proof, §3](quartic-return.md) by dividing by $h=t(\log_2 Q)/2$ so they sum to one. The number $M$ of small places is at most $d\omega(Q)$ where $\omega(Q)$ counts distinct prime divisors.

Fix an integer $b>B+1$. Under the matrix hypothesis take $B=0$, $b=2$. For large $d$, among the products $D_S=\prod_{i\in S}D_i$ on $b$-element subsets at least $\binom db/d^B\ge2M$ have the same square class, by §2. Denote this collection by $\mathcal S$ and fix $S_0\in\mathcal S$. For each $S\in\mathcal S$ choose $y_S\in L$ with $y_S^2=D_S/D_{S_0}$. Use product notation for $f_S,F_S$ as well. Define a real unit vector
$$
 v_S=\left(\sqrt{w_v}\ y_S f_{S_0}(z)/f_S(z)\right)_v.
$$
The local ratio multiplying $\sqrt{w_v}$ is a sign, interpreted in $\mathbb R$.

Writing $N=|\mathcal S|$, the Gram matrix has trace $N$ and rank at most $M$. Its squared entries therefore sum to at least $N^2/M$ by Cauchy–Schwarz on eigenvalues. Removing the diagonal gives the Welch bound
$$
 \max_{S\ne S'}|\langle v_S,v_{S'}\rangle|^2\ge
 \frac{N-M}{M(N-1)}\ge\frac1{2M}.
$$
Take such a pair. For the symmetric difference $T=S\triangle S'$,
$$
 Y=y_Sy_{S'}F_{S_0}(z)/F_{S\cap S'}(z),\qquad Y^2=F_T(z).
$$
The local sign of $Y/f_T(z)$ is the product of the corresponding signs in the vectors. Thus, changing the sign of $Y$ if needed, its weight of agreement with $f_T(z)$ is at least $1/2+\delta$ with $\delta=1/\sqrt{8d\omega(Q)}$. Crucially $2\le|T|\le2b$ and $T$ is proper since it has even cardinality and $d$ is odd.

For bounded $d$ under the matrix hypothesis, take $T=\{0,1\}$ and $Y=F_0(z)\sqrt{D_1/D_0}$. The small places over each $\ell\mid Q$ have weights proportional to their local degrees, summing in degrees to $d$ on the small side. Hence the signed degree sum $s_\ell$ is odd and bounded by $d$ in absolute value. The total signed weight
$$
 \frac{\sum_{\ell\mid Q}s_\ell v_\ell(Q)\log_2\ell}{d\log_2 Q}
$$
is uniformly separated from zero by unique factorization and finiteness. This again gives a positive surplus $\delta$.

## 4. Uniform height estimate

Put $D=|T|\varphi(m)/d$. For $F_T$ the linear coefficient is a unit at some dyadic place by [the linear coefficient argument](aligned.md#4-applying-the-determinant-estimate-over-a-number-field), which needs only a nonempty proper union of cosets. At every complex embedding $F_T$ has simple roots on the unit circle, giving the elementary bound $2^D$ on the closed disk. Its square root has all Taylor coefficients bounded by $2^{D/2}$ by Cauchy's estimate.

For clarity when $\delta$ can shrink, apply [the two adjacent Padé approximations](normal.md) with degrees $j,l$ such that $l=\lceil D/\delta\rceil$, $j=l+D/2$, $s=j+l$. All scaled coefficients cost $O(s^2)$ bits uniformly. Indeed the minors before scaling are bounded by $l!2^{lD/2}$, truncation adds $O(D+\log s)$ bits, and the scaling costs $2(jl+j+l)$ bits. As in the cited product formula, use the nonzero approximation at $(z,Y)$, gaining order at least $s-1$ on matching places, paying at most $2(s-1)$ bits at two. This gives
$$
 h\big((s-1)(1/2+\delta)-j\big)\ll s^2 .
$$
The parenthesis is $\delta(s-1)-D/4\ge D$, so $h\ll D/\delta^2\ll_{P,Q,B}\varphi(m)$, a contradiction for large $C$. No asymptotic estimate with fixed field degree is used.

## 5. A stronger rank bound by taking tensor powers

The polynomial size assumption on the 2-torsion can be weakened substantially. Keep the dyadic alternatives in the statement and write
$$
 r=\dim_{\mathbb F_2}\operatorname{Cl}^+(L)[2].
$$
For any fixed $\epsilon>0$, in sufficiently large degree it suffices that
$$
 r\le(1-\epsilon)d .
$$
The constants may now depend on $\epsilon$ and the sequence. For cube-full indices and large $d$, even $r\le d-3\log_2 d$ suffices.

To prove the first assertion, use §3 with subsets of size $\lfloor d/2\rfloor$. The largest collection of one square class has size $N\ge2^{d-r}/(d+1)$ subsets. We must now find a correlation bounded below by a positive constant, since a symmetric difference may contain nearly all the pieces.

Take the $j$th tensor powers of the unit vectors, with $j=\lfloor c d\rfloor$ for a small positive constant $c$. Their inner products are the original inner products raised to the $j$th power. They lie in the space of symmetric tensors, of dimension
$$
 R=\binom{M+j-1}j\le \left(\frac{e(M+j)}j\right)^j.
$$
As $M\le d\omega(Q)$ we may choose $c$ so small that $R\le2^{\epsilon d/2}$ for large $d$, since $c\log(1/c)\to0$. Then $N\ge2R$. The Gram argument in §3 now gives a pair of distinct subsets with original absolute inner product at least $(2R)^{-1/(2j)}$, bounded below independently of $d$. Their symmetric difference is again proper since its size is even and $d$ is odd. Section 4 therefore gives $t\ll_{P,Q,\epsilon}\varphi(m)$.

In the cube-full case $r\le d-3\log_2 d$ gives $N\ge d^3/(d+1)\ge2M$ for large $d$, so using §3 directly gives a correlation $\gg_Q 1/\sqrt d$. Section 4 yields $t\ll_{P,Q} d\varphi(m)$. However $a\ge3$, $d\le(q-1)/2$ and $k^3\le H$ imply
$$
 \frac{t}{d\varphi(m)}
 =\frac{q^{a-1}H}{k d(q-1)\varphi(k)}\ge\frac{2H}{k^2}\ge2H^{1/3}\longrightarrow\infty.
$$
This is a contradiction. These estimates are necessary rank growth at a hypothetical failure. No general upper bound on narrow class rank is assumed.

**Finite check.** Run `python3 -B audit_odd_return.py`. Among primes below 50,000 satisfying $q\equiv-1\bmod24$, $q\equiv1\bmod5$ and $(7/q)=1$, 82 of 83 have full rank for $d=5$. Of these, 17 also have $3$ a fifth power. At $q=43151$ the rank is one. The script also checks the sign product and Gram inequality on 40 synthetic examples. The prime counts measure only the stated sign test. They establish neither an asymptotic density nor an actual return at any such prime.

This is a proof draft, without priority or formal verification claims. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in the argument and checks.
