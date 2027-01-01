# Two odd orbits without a restriction on doubling

[Base argument](orbit-descent.md) · [Lean iteration](SplitOrbit.lean) · [Lean output](split-orbit-lean.txt) · [Finite checks](audit-split-orbit.py) · [Output](audit-split-orbit.txt)

**Paper proof for review.** The subgroup $H$ in the two-orbit argument can be chosen outside the decomposition group at two. A single binary rank test then controls both the signs of the starting point and every ambiguity in the subsequent halvings. For the last step a trace replaces tangent interpolation. The test is sufficient. We do not know that it succeeds for every prime.

Keep §§1–4 of [Two odd orbits](orbit-descent.md) through the formal Picard construction, with $G$ cyclic of order $d=(p-1)/2$, $D_2=\langle2\rangle$, **any** odd subgroup $H$ of order $h>1$, and $I=H\cup kH$ two distinct cosets. Write $M=K^H$, $B=\mathcal O_K/2$, $g=h-1$, $e_H=1+\sum_{u\in H}u$. The point $D$ still means $[\infty^--\infty^+]$. The local group in this note is $J_2=\prod_{v\mid 2}\mathcal J(M_v)$. Put
$$
 r=[G:D_2],\qquad b=[G:HD_2],\qquad
 \mathcal T=\sum_{u\in D_2}u:B\to B^{D_2}.
$$
Thus $r,b$ count the dyadic places of $K,M$, respectively. The trace is the componentwise absolute binary trace. Use each applicable coefficient row of the base argument separately. Require the initial square ratios of $1-ta_i$ there, as before. In particular full circular digit rank in $K$ suffices whenever $Q\not\equiv2\pmod4$.

## 1. Test for one pair of cosets

Use the projected Kummer digit pair representing the two orbits as in §§3–4 of the base argument. Take $\chi$ to be the linear map sending a point of $J_2$ to the mismatches in the adjacent real sign tests recovered from those digits. First assume the projected circular digit rank is $d-d/h$. Then $\chi$ is defined on all of $J_2$ and vanishes on global points. Section 4 below allows weaker rank. Put $S=\sum_{i\in I}a_i\bmod2$.

The following conditions rule out failure for this row.

1. In the subset calculation below, the map to mismatches has rank $2r-b-1$.
2. Some $i,j\in I$ have $\mathcal T((1+S)(a_i+a_j))\ne0$.
3. If depth two is allowed in the row, some $i,j\in I$ have $\mathcal T(a_i+a_j)\ne0$.

These are matrix and field operations. No search over masks, local halves, depths or coefficients is needed. For the infinite center, condition 3 is automatic for $H\not\subset D_2$. Indeed the $\eta_i$ form a binary basis of $B$ by the cyclotomic relation, and their traces are sums on distinct $D_2$-cosets. In general selecting $I$ to meet two cosets of the stabilizer of $\mathcal T(a_1)$ suffices for condition 3. Condition 2 need only be tested for one representative of each orbit of ordered pairs under $H$. At $c=\pm2$ the third test is unnecessary. In fact $1/\eta_i$ is $u+u^2$ for $u=1/(1+\zeta^i)$ in characteristic two, so its trace is the same for all $i$, equal to 0 or 1 according as $2^{|D_2|}=1$ or $-1$ modulo $p$.

## 2. A matrix for all choices of halves

Write $R_i=(a_i,0)$ and $B_i'=[R_i-\infty^+]$, so $2B_i'=D$. For a subset $U\subset I$ set
$$
 Y_U=\sum_{i\in U}B_i'-\lfloor |U|/2\rfloor D.
$$
Even subsets give all 2-torsion, odd subsets all halves of $D$, with equality exactly up to complementation within each parity. This follows from the usual even-subset description by translating an odd subset by a singleton, and $\sum_i B_i'=hD$ by the divisor of $y$. At each $v\mid2$ the local Galois action on the roots is $H\cap D_2$, of odd order, so invariance modulo complements implies invariance as a subset.

To work at all places together, specify two elements $w_1,w_k$ of this binary algebra of dimension $r$. Set $w_{ou}=u(w_o)$ for $o=1,k$ and $u\in H$. At any dyadic place of $K$ this gives the indicator vector of a subset. The data are precisely the equivariant choices at places above $M$ by the decomposition group description. The space has dimension $2r$. Complementing independently at each place of $M$ accounts for a $b$-dimensional subspace of constant-on-roots vectors. Modulo this subspace we have independent choices, place by place, of torsion or of a half of $D$.

For the digit at $i$, before applying $e_H$, use
$$
 C_i=\sum_{j\ne i}\big(w_j L(a_j-a_i)+w_i L(a_i-a_j)\big).
$$
Indeed evaluation at $R_j$ gives $a_j-a_i$ for $j\ne i$, and the missing factor at $R_i$ is represented by $\prod_{j\ne i}(a_i-a_j)^{-1}$ on dividing $x-a_i$ by the square of the local parameter $y$. Ratios at either infinity are 1. This proves the formula modulo common digits. Project $C_1,C_k$ by $e_H$ and feed them to the adjacent-pair mismatch map. The result is linear in $w_1,w_k$ and equals $\chi(Y_U)$ locally assembled over all places.

Besides the $b$ complement directions the kernel contains the constant subset $H$, since $Y_H$ is a global half of $D$. Its parity is odd at every place. Thus condition 1 says that the only choices with zero mismatch are zero everywhere and $Y_H$ everywhere. In particular **local 2-torsion meets the kernel trivially**, even when many local halves exist. The count treats the two parities formally and does not require a separate proof that $D$ is nonzero.

## 3. Deep iteration and the last trace

Write $\mathcal F_j$ for the formal subgroups of the model in the base proof. Every point in $\mathcal F_1$ has zero Kummer digits. Here is a justification independent of local divisibility. After an unramified extension at each place, pick $g$ smooth finite points with distinct residue abscissae and $f f'$ nonzero, lifting them to sections. The Abel map taking the sum of differences from these sections identifies their product of formal disks with $\mathcal F_1$ over that extension. Its differential is invertible by the Vandermonde determinant for $x^jdy/f'(x)$, using the dualizing basis in §4 of the base proof. In a disk the change in $y$ is in $2\mathcal O$, so that in $y^2$ is in $4\mathcal O$, and $f'$ a unit forces the change in $x$ into $4\mathcal O$. All ratio digits are zero and this descends by injectivity of the residue field map. Consequently $\chi$ vanishes on $\mathcal F_1$. Every global point in $\mathcal F_1$ admits a global half by projected descent. The same holds for a point locally equal to either a formal point or $D$ minus a formal point at each place, since $D$ has zero digits.

At depth two condition 3 already contradicts square ratios. Indeed $(1-ta_i)/(1-ta_j)$ is $1+4(a_i+a_j)$ modulo eight, and a square of this form requires zero absolute trace by the Artin–Schreier equation.

At depth $m\ge3$, at every place the chosen local branch $Z$ in [§5](orbit-descent.md#5-bringing-the-candidate-into-the-formal-neighborhood) is in $\mathcal F_{m-1}$ with leading vector $e$, the last basis vector. Its formal half belongs to $\mathcal F_1$. A global half of $T$ exists and locally differs from these formal halves, with signs reversed where necessary, by a tuple $Y_U$. This tuple has zero mismatch. Condition 1 forces the same branch everywhere. After global reversal if necessary, take $T=Z$ locally. Repeatedly halve $m-2$ times. At each step the difference between a global half and the designated formal half is local 2-torsion with zero mismatch, hence zero. We get a global $W\in\mathcal F_1$ with leading vector $e$, so $W$ must have a global half.

We compute the local Kummer square classes of any such $W$ using one representative per place. Differences in $\mathcal F_2=2\mathcal F_1$ have trivial classes.

* When $S\ne0$, choose $v=1+2S_0$ at infinity with $S_0=\sum a_i$ before reduction. Solve $v^2=F(t)$ on the smooth disk by $F'(0)=-S_0$. This gives $t\equiv4(1+S_0)\pmod8$, and $[P-\infty^+]$ has leading vector $e$ by the differential $-dv/F'(t)$. The case $t=0$ is permitted here.
* When $S=0$, take $t=4$ on the analytic square root branch at infinity of §5 of the base proof. It gives the same leading vector and again $t/4\equiv1+S\pmod2$.

The ratio is therefore $1+4(1+S_0)(a_i+a_j)$ modulo eight. Condition 2 contradicts local halving. In particular dropping the factor $1+S$ in the deep test would be incorrect.

## 4. Allowing ambiguity in the projected digit

Here is a variant for selecting orbits when the projected digit is deficient. Require that the **combined** projected columns $(L,N)$ of circular units, including their real sign patterns, have rank $d-d/h$. By the unit and relative index argument of §2 of the base proof these units then span $e_H\mathcal S$ and the combined map is injective on that component. Denote the column space by $C$. Let $P$ map two projected sign vectors to all adjacent-pair mismatches after expansion under $H$. Require that the map
$$
 ((l_1,n_1),(l_k,n_k))\longmapsto(l_1,l_k,P(n_1,n_k))
 \quad\text{on }C^2
$$
be injective. This permits a kernel for $L$ alone. For a global point the two projected coordinate classes belong to $e_H\mathcal S$ because each is a product of pair ratios, and they have the same projected signs as in the base argument. Thus zero digits still force trivial projected classes, giving global halving. For general local points define $\chi$ as the digit pair modulo the subspace of pairs $(l_1,l_k)$ obtained from $C^2$ with $P(n_1,n_k)=0$. This linear test vanishes on global points, so all three conditions remain sufficient using this quotient for condition 1. The separate initial Lucas ratio requirement is unchanged. The finite checks below use the simpler full-digit option.

## 5. Checks and scope

Run `python3 -B audit-split-orbit.py` with assertions enabled and SymPy installed. All three rows use $k=2$. The last two columns give the ranks of the local choice space modulo complements and of the mismatch map for **each** of the five centers.

| $p$ | $h$ | order of 2 in $G$ | $r$ | $b$ | $2r-b$ | rank |
|---:|---:|---:|---:|---:|---:|---:|
|127|3|7|9|3|15|14|
|241|5|12|10|2|18|17|
|641|5|32|10|2|18|17|

All deep tests and all required shallow tests pass the stated nonvanishing conditions. At 641 the decomposition group has no nontrivial odd subgroup whatsoever. Thus the restriction to subgroups of the doubling group is genuinely removed. These checks imply the proposed witness result for these primes at $p,2p$ for $Q\not\equiv2\pmod4$. For $Q\equiv2\pmod4$, [the trace screen](trace-screen.md) works with multipliers $11,37,12$ at 127, $21,40,2$ at 241 and $27,107,106$ at 641. The Lean theorem `threeScreens` checks the three scans. Thus all coefficient rows are covered for these examples, and [liftAll](FiveStops.lean) transfers the conditional base theorem to every $2^a p^b$, $a\ge0,b\ge1$. No density or uniform success statement on the primes is claimed.

[SplitOrbit.lean](SplitOrbit.lean) proves the kernel implication and conditional all-depth iteration replacing uniqueness by torsion detection. Build after `OrbitDescent.olean` and `TraceScreen.olean` in the same Lean environment. The Jacobian descent, analytic input, trace and finite matrices are paper or Python calculations. The checker reuses the binary cyclotomic arithmetic of the base argument, so is not an independent implementation.
