# Direct unit-image audit of the last six conductor pairs

[Draft under review](moving41.md) · [Alternative test](audit-units42.py) · [Results](units42-checks.txt)

The six conductors passed all 30 charts using a different global test. The new test dispenses with the reciprocity equations by using the image of actual units. It shares the local half formulas and some residue code with the draft. This is an audit of a paper argument and its finite calculations. It leaves the analytic class number, Picard and Kummer inputs outside Lean.

## 1. What the projected index gives

Use the notation of [the index argument](moving41.md#1-why-the-combined-rank-suffices), with $d=[K:\mathbb Q]$, $j=|J|$, $m=d/j$ and $L=K^J$. Here are the points where an unnoticed factor of two could change the answer.

* The primitive even sine sum over representatives modulo sign has absolute value $\sqrt{f_\chi}|L(1,\overline{\chi^*})|/2$. There are $d-m$ factors. The ratio of the two ordinary class number formulas contributes $2^{d-m}$, since both fields have two roots of unity. The conductor-discriminant factors cancel the square roots. This gives $h_KR_K/(h_LR_L)$.
* The invariant log lattice has covolume $\sqrt m\,j^{(m-1)/2}R_L$. A unit whose log vector is $J$-invariant has $|\sigma u/u|=1$ for every $\sigma\in J$ at every real embedding. Its conjugates under $J$ differ by signs, and a sign character on an odd group is trivial. The projected log lattice of the full units therefore has covolume $j^{1-m/2}R_K/R_L$.
* Before applying the operator of primitive sine sums, the projected group ring has covolume $j^{-m/2}$. For one coset the Gram matrix obtained by dropping the last projected basis vector is $I-\mathbf{1}\mathbf{1}^t/j$, of determinant $1/j$. For the sine-unit lattice the ratio to this volume is a positive rational number $c$ with $v_2(c)=0$. To check the latter, decompose over an unramified splitting ring for $J$. Every nontrivial factor has at least one inertia group with nontrivial odd character. Excluding those groups leaves a direct product of the remaining 2-inertias, since simultaneous sign cannot be supported on a proper subset of the primes. On the ordinary basis of coset translates of tensors $S_\ell,t_\ell^a$, $a<b_\ell-1$, replacing $t_\ell^a$ by $t_\ell^a D_\ell$ adds only terms with more sum factors. This remains true if Frobenius moves the coset. Conversely the missing last translate is obtained from $S_\ell D_\ell=S_\ell(1-F_\ell)$ by induction on the number of $D$ factors. This proves the determinant comparison over the fraction field of the splitting ring. Applying differences to obtain units does not change this localized lattice because $E=j^{-1}\sum_{\sigma\in J}(1-\sigma)$.

Thus the ratio of projected log volumes is $c h_K/(j h_L)$. Only this rational ratio needs a 2-adic valuation. Full combined rank proves equality of the two projected unit lattices over $\mathbb Z_2$ by reduction modulo 2. Norm and extension identify the invariant ordinary 2-class group with that of $L$, so the moving 2-class group vanishes.

For $A=H,J$ write $e_A$ for the binary moving projection. The useful stronger formulation follows from the elementary exact sequence
$$
0\longrightarrow U_K/U_K^2\longrightarrow
\{x\in K^\times/K^{\times2}: v_{\mathfrak p}(x)=0\bmod 2
\text{ at every finite prime}\}\longrightarrow
\mathrm{Cl}(K)[2]\longrightarrow 0.
$$
The last map takes the class of the fractional ideal whose square is $(x)$. The projection is exact and $e_H e_J=e_H$. Therefore **every projected class with even valuations is represented by a projected unit**, and its digit and sign pair lies in the computed column span. Full combined rank also makes the pair injective on these classes. This avoids a second appeal to class field theory for detection.

## 2. A genuine obstruction in the fixed field at 1785

There is a useful negative control for [the central argument](moving41.md#3-when-there-is-only-one-odd-orbit-available). Let $M=K^H$ and $t=(19+\sqrt{21})/2$. The positive, everywhere unramified square classes in $M$ really do have a **nonzero fixed class**.

Indeed $t\bar t=85$, and both embeddings are positive. The primes of its quadratic field dividing $t$ lie over 5 and 17. Both have even ramification index in $M/\mathbb Q(\sqrt{21})$ since $M$ contains $\sqrt5$ and $\sqrt{17}$. At 2 the Frobenius conjugates $\sqrt{21}$, as $21\equiv5\bmod 8$. Thus
$$
t^2-\sigma_2(t)=20t-104\equiv0\bmod4.
$$
The associated quadratic extension is unramified there too. The class is fixed since $\bar t/t=85/t^2$ is square in $M$. At the completely split prime 42841 the two values of $t$ are 26520 and 16340, both nonsquares.

In fact the fixed space has dimension **exactly one**. In coordinates dual to $21,5,17$, inertia paired with a Frobenius lift gives constraints on the three commutator entries $(b_{12},b_{13},b_{23})$ with rows $(1,1,0),(0,0,1),(1,1,0),(0,0,1)$ in prime order. Commutator forms are additive in the square class, as seen by multiplying the two square roots in the compositum. Their kernel is zero. An abelian lift would be totally real, unramified at 2 and outside $N$, tame at every odd prime, so Kronecker–Weber puts it in the maximal real abelian 2-field of conductor dividing $N$, already $M$. The rows above leave at most one dimension, attained by $t$. This proves the fixed-space claim and avoids the auxiliary conductor bound for a product twist.

The subspace split at all places over 42841 is stable. Any nonzero such binary space would contain a fixed vector for the 2-group, impossible by the explicit nonsquares. The separate residue enumeration in the new program takes the literal corrections $1+b\eta_i$ for $b=0,1,-1$. It admits zeros when checking agreement within triples. The only survivors for $b=0$ are $\infty,2,-2$, and for $b=\pm1$ only $-b$ survives. For each survivor every entry is nonzero and all corrected characters agree. The sign-interval assertion was also rerun with [central41.py](central41.py). Hence the comparison $v/(kv)$ in the draft lies in the subspace just proved zero. Dropping the auxiliary splitting condition altogether would invalidate this vanishing argument.

## 3. Alternative pair test

For each $A$ compute the subspace $W_A$ of pairs (digit, signature) spanned by projected sine units. In the initial $Q\equiv 2\bmod4$ row the test rejects $(e_J\eta_2,e_J s)$ for every prefix $s$. In the other rows it tests $(0,e_J(s+s_\lambda))$ for the three possible correcting signatures. Only zero passes. The even-valuation hypothesis uses $N/\ell>\ell+1$ and $N/\ell>6$ for all $\ell\mid N$. In particular the correcting factors are units at the index primes.

For each center let $P$ record sign disagreements within sorted adjacent pairs. Require injectivity of $P$ on the two copies of $K_0=\{s:(0,s)\in W_H\}$. Test a digit pair against
$$
\{(l_1,l_2): (l_i,s_i)\in W_H,\ P(s_1,s_2)=0\ \text{for some }s_1,s_2\}.
$$
Eliminate every digit pivot before reading the remaining digits and the sign mismatch. Allow the entire image $P(K_0,K_0)$ as ambiguity in that mismatch. This gives a linear obstruction on local digit pairs modulo the ambiguity. At digit pair zero, injectivity forces both projected signatures to vanish, so both classes are trivial by §1.

| $N$ | $\dim W_J$ | $\dim W_H$ | Digit rank on $W_H$ | $\dim K_0$ | Paired kernel rank | Torsion rank | With branch masks |
|---:|---:|---:|---:|---:|---:|---:|---:|
|1155|224|160|144|16|32|0|3|
|1365|256|192|172|20|40|32|39|
|1785|256|256|256|0|0|0|15|
|1995|416|288|288|0|0|0|11|
|2145|448|384|384|0|0|0|7|
|2415|512|352|352|0|0|0|3|

The last three columns hold in all five charts. At 1365 the terminal trace equations have no solution. Elsewhere the deep obstruction survives torsion, and every required shallow obstruction survives even after allowing branch masks.

## 4. Checks on the geometric interface

* The [collision lemma](geometry25.md) applies here in its disjoint-image or decomposition-group cases. In the former case the inertia fibers in either orbit have odd size and equal valuation parities. The curve equation forces the shifted sum of each such fiber to vanish, making the original parities constant across labels. In the latter case projection kills the valuation vector. At other primes the distinct reductions suffice. Hence §1 applies to each projected Kummer representative of a global class.
* The product of all evaluation classes is square. The two orbit sums agree, so subtracting them preserves every ratio and every adjacent sign equality. Trivial projected classes give a global half by the splitting-field Kummer pairing and odd norm descent of [orbit-descent §3](orbit-descent.md#3-from-local-divisibility-at-two-to-a-global-half). No local uniqueness is assumed at 1365.
* In [closed-orbit §1](closed-orbit.md#1-the-calculation), the last tangent coordinate reads the coefficient of $X^{2g-2}$ in $f_i'$. This is $E_2^{(i)}$ since $2g-1$ is odd. The torsion space has dimension $2(r-b)$ and adding reversal masks gives $2r-b$, where $r,b$ count dyadic places upstairs and downstairs. The computed kernel on this larger space consists precisely of the constant reversal. This is the input for synchronization in [closed-orbit §4](closed-orbit.md#4-applying-the-result-to-lucas-failures).
* The new test verifies the digit of each sine unit by expanding the integral Laurent sum and counting unordered pairs of monomials. It also checks each directed $D_{ij}$ against the $\delta$ formula. In the reciprocal charts the numerator of $a_i-a_j$ is $\eta_j-\eta_i$. The older tensor check uses the opposite numerator in these charts, shifting each off-diagonal digit by 1. This has no effect after projection because $\sum_j(C_i+C_j)^2=(\sum_j C_j)^2$ for $2h$ entries and the sum is $H$-invariant, including with branch masks. At infinity no adjustment applies.

Run **python3 -B audit-units42.py** with Python 3.10+, SymPy and assertions enabled. The tensor basis, local Artin–Schreier solver, chart ordering and branch calculations are adapted from [audit-moving41.py](audit-moving41.py). The global image test and direct digit checks are additional. The Picard integrality and analytic neighborhood arguments of [automatic-samples.md](automatic-samples.md) and [orbit-descent.md](orbit-descent.md) are still paper dependencies. Passing these calculations does not certify the other conductor families or the reduction of the full index range.
