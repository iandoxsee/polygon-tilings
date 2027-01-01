# Computing every local half from the roots

[Starting descent](orbit-descent.md) · [Local geometry](automatic-samples.md) · [Split primes](split-orbit.md) · [Composite conductors](composite-orbit.md) · [Lean](ClosedOrbit.lean) · [Program](closed-orbit.py) · [Output](closed-orbit.txt)

**Research theorem on paper, with partial Lean checks.** For a double cover built from two odd orbits, the entire local half calculation reduces to two Artin–Schreier equations and a linear map. These equations give both an exact test for local divisibility of formal points and all possible projected digits of their halves. They work at every genus of this construction, including when the roots split at two. No choice of auxiliary residue points, interpolation, or enumeration of branches occurs in the test.

This is a local statement. Its application to Lucas sequences still requires a global square-class argument and a nonvanishing test. We give a common sufficient criterion below. Nothing here asserts success at every conductor.

## 1. The calculation

Use the notation of the [base argument](orbit-descent.md). In an abelian extension $K/\mathbb Q$ unramified above two let $H$ have odd order $h>1$, $M=K^H$. The $2h$ roots of $f$ are dyadically integral, distinct modulo every prime above two, and form two free $H$-orbits $I_1,I_2$. Put $g=h-1$, $B=\mathcal O_K/2$, $e_H=1+\sum_{\tau\in H}\tau$, $S=\sum_i a_i\bmod 2$. All displayed residue operations are in characteristic two. The Frobenius at two is $\sigma$. Write $A(z)=z^2+z$ and
$$
 \delta a=(\sigma a-a^2)/2\bmod 2,\qquad
 D_{ij}=L(a_i-a_j)=
 \frac{\delta a_i+\delta a_j+a_j(a_i+a_j)}{(a_i+a_j)^2}
 \quad(i\ne j),\qquad D_{ii}=0 .
$$
Here $D_{ij}+D_{ji}=1$ off the diagonal. Only the lifts modulo four enter this formula.

Take a tuple of local formal points $Z\in\mathcal F_1$ over the dyadic completions of $M$, of leading vector $V=\log Z/2\bmod2$ in $(B^H)^g$. Use coordinates dual to $x^r dx/(2y)$ for $0\le r<g$. Let $f_i=f/(X-a_i)$, reduced modulo two, and put
$$
 \nu_i(V)=\sum_{r=0}^{g-1} [X^{2r}] f_i'(X)\, V_r^2 .
$$
For one representative of each orbit solve
$$
                 A(C_i)= e_H\nu_i(V),\qquad C_i\in e_H B.                 \tag{1}
$$
Extend equivariantly to all indices. A solution in $B$ can simply be projected. Thus a nonzero absolute trace at one field factor rules out a solution, and these are the only field obstructions.

**Claim.** $Z$ has a local half at every place if and only if (1) is soluble. For the full set of possible projected digits of those halves use all the solutions in
$$
       Z_i(C)=C_i+\sum_j D_{ij}(C_i+C_j)^2,\qquad
       \mathcal L_i(C)=e_H Z_i(C).                                        \tag{2}
$$
Store just the two representative entries of $\mathcal L$. Differences between entries recover pairwise Kummer digits. To compute halves of $Z+wD$ where $D=[\infty^--\infty^+]$ and $w\in B^H$, $w^2=w$, add $w$ to all the $C_i$ of the **second** orbit before (2). Here $wD$ selects $D$ or zero by place. The formulas describe the set of digits, without assuming distinct halves give distinct digits.

When $H\subset\langle\sigma\rangle$, the solutions of (1) are unique and automatic. For $n=\operatorname{ord}(\sigma)/h$, the inverse of $A=1+\sigma$ on $e_H B$ is
$$
  (1+\sigma+\cdots+\sigma^{n-1})
  (\sigma^n+\sigma^{3n}+\cdots+\sigma^{(h-2)n}).
$$
Multiplying by $1+\sigma$ gives the sum of the nonidentity elements of $H$, which acts as 1 there.

## 2. From a smooth point to a formula

Over a finite residue extension take an allowed sample $x$ of [the local argument](automatic-samples.md), so $f(x)f'(x)\ne0$. Algebraic identities may be checked over a common residue splitting field. Put
$$
 c_i=f_i(x)/f'(x),\qquad V_r(x)=x^r\sqrt{f(x)}/f'(x).
$$
We use $c_i$ for residue weights here. Then $\sum c_i=1$ and
$$
        A(c_i)= f(x) f_i'(x)/f'(x)^2
               =\nu_i(V(x))+x^{2g} f(x)/f'(x)^2 .
$$
Indeed $f'=f_i+(X+a_i)f_i'$, and $f_i'$ is monic of degree $2g$ with only even powers. The extra term is independent of $i$. See [sampleAS](ClosedOrbit.lean).

Let $L_i=L(\tilde x-a_i)$ using the abscissa of the lifted point. Its product equation gives $\sum_i L_i=0$. The identity
$$
 D_{ij}(c_i+c_j)^2+(c_i+c_j)c_j
                       = L_i c_j^2+L_j c_i^2
$$
follows by multiplying by $(x+a_i)^2(x+a_j)^2/(f(x)/f'(x))^2$ and using
$(x+a_i)^2L_i=\delta\tilde x+\delta a_i+a_i(x+a_i)$.
The diagonal is zero on both sides. Sum over $j$ to get
$$
                         L_i=1+Z_i(c).
$$
See [pair and sumDigit](ClosedOrbit.lean). In a local extension, $\delta$ uses its unramified Frobenius. It restricts to the indicated operator on the roots.

Both identities are additive in the sample data, after discarding terms common to all indices. For an equal-degree difference of divisors supported on these samples, trace by summing the simultaneous conjugates of the index and the coefficient. The lifted divisor represents a class $Y$ whose double is formal with leading vector the sum of the traced $V(x)$, by $2[P-\infty^+]=[P-\iota P]+D$. The new weights have total zero. Their sums on the two orbits coincide, so adding this common sum to every weight gives $C_i=e_H c_i$. This normalization changes every $Z_i$ by the same amount. The common term in the first identity is invariant and disappears under projection. This proves (1) and (2) for these halves. In particular $\sum_i Z_i(C)=0$, also directly from $D_{ij}+D_{ji}=1$ and $\sum C_i=0$.

Every half of a formal point is integral on the Picard model by [the integrality argument](automatic-samples.md). Its reduction can be represented by an equal-degree difference on the allowed smooth locus. Replacing it by a lift of that difference changes it by a formal point, which has zero ratio digits and doubles into $\mathcal F_2$. Thus the equations are necessary for **all** halves. This uses no assumption that infinity is smooth on the special fiber.

## 3. Why the equations are sufficient and no digits are lost

Work at one place of $M$ with residue field $k$. Let $t$ be the number of places of $K$ above it. On the roots the local Frobenius has $t$ cycles of equal odd length in each orbit. The dimension of local rational 2-torsion is $2t-2$ by the even-subset description modulo complements. By [the exact dimension calculation](automatic-samples.md), the leading vectors admitting halves form a subspace of $k^g$ of codimension $2t-2$ over $\mathbb F_2$.

We show independently that (1) imposes exactly that many conditions. The trace of $\nu_i$ from the splitting residue field to $\mathbb F_2$ is constant on each cycle. The sum of traces over the cycles in each orbit is the same in both orbits because $\sum_i f_i'=f''=0$. Consequently (1) asks precisely for the $t$ trace bits **within each orbit** to be equal. Indeed projection adds their sum, and $t$ is odd. There are $2t-2$ comparisons.

A nontrivial dependence among the comparisons would select a nonempty union $U$ of cycles with an even number selected in each orbit. It is proper because $t$ is odd. Summing the corresponding traces amounts to tracing down to $\mathbb F_2$ from $k$ the expression with coefficients given by the polynomial
$$
 \sum_{i\in U} f_i'=(f_U'f_{U^c})'= f_U'f_{U^c}',
 \qquad f_U=\prod_{i\in U}(X-a_i).
$$
Indeed the sum over a cycle first takes the relative trace to $k$. The polynomial is defined over $k$. Its top degree $2g$ cancels since $|U|$ is even, so all its coefficients occur in the tested coordinates. Both derivatives in the product are nonzero because the two products have simple roots. This contradicts trace duality and the bijectivity of squaring in $k$. The derivative and simple-root steps are [proved in Lean](ClosedOrbit.lean). Necessity and equal codimension now prove sufficiency.

Finally the differences of solutions of (1) are exactly the equivariant idempotent weights with sum zero in each orbit. They represent all local 2-torsion by the same subset description, normalized by complementing if necessary. On idempotent weights $w_i$, formula (2) agrees after projection with the [branch-point formula](split-orbit.md#2-a-matrix-for-all-choices-of-halves)
$$
       \sum_{j\ne i}(w_jD_{ji}+w_iD_{ij}).
$$
The two formulas differ before projection by $\sum_j w_j$, a common digit. This also handles the odd subset $I_2$, a global half of $D$. Adding these classes to one actual half attains every digit in the claim. This finishes the proof.

## 4. Applying the result to Lucas failures

Assume the starting square ratios have been obtained for this pair of orbits, and that the global argument recovers the real signs of projected classes from their digits and gives global halves for global points with zero pair digits. See [prime conductors](orbit-descent.md#3-from-local-divisibility-at-two-to-a-global-half) and [squarefree composite conductors](composite-orbit.md). The separate row $Q\equiv2\bmod4$ uses its own sign test. For each remaining center compose (2) with the real sign comparisons in root positions $(1,2),(3,4),\ldots$ at every embedding. Call the resulting binary linear map $R$. A global half requires zero mismatch.

Let $r,b$ be the numbers of dyadic places of $K,M$. Take the two spaces of weights
$$
 \mathcal T=(\ker A\cap e_H B)^2,\qquad
 \mathcal B=\mathcal T+\{(0,w):w\in B^H,\ A(w)=0\}.
$$
Their dimensions are $2(r-b)$ and $2r-b$. The first gives all torsion choices. The second also permits reversal of the branch separately at each place. In the second space $(0,1)$ always has zero mismatch, being a global half of $D$. Use the following checks.

* **Deep branch and iteration.** Require rank $2r-b-1$ on $\mathcal B$. This implies injectivity on $\mathcal T$. For $m=v_2(t)\ge3$, the starting local branches have formal parts in $\mathcal F_2$. Their formal halves have zero digits, so the kernel condition forces one branch everywhere, up to a global reversal. Every subsequent global half down to depth one agrees with the formal choice since their difference is local 2-torsion with zero mismatch. These steps use [the split argument](split-orbit.md). A global $W$ of leading vector $e$, the last coordinate vector, must now have a global half. Solve (1) for $V=e$. Insolubility, or $R(C)\notin R(\mathcal T)$ for one solution, excludes failure.
* **Second digit when $S=1$.** If the last test gives no contradiction, use $V=e'+\rho e$ as in [the corrected expansion](orbit-descent.md#6-the-contradiction-and-the-second-digit), with $e'$ penultimate and $\rho^2=\delta(\sum_i a_i)$. Indeed $W-D\in\mathcal F_2$. Its global half coincides with the formal choice by torsion detection. Its leading vector is this $V$ up to a common bit times $e$, which can be discarded since $e$ admits a solution with zero mismatch. Apply the same obstruction modulo $R(\mathcal T)$.
* **Shallow branch.** At $m=2$, solve $A(z)=S$ in $B^H$, stopping with a contradiction if impossible. Use $u=z/S$ where $S\ne0$ and $u=1$ elsewhere. Take $V=ue$. The other local choices differ by $D$ at the level of the points modulo $\mathcal F_2$, up to sign. Indeed on the smooth disk the alternative changes the leading vector by $e/S$, the vector of $D$. On the singular disk the analytic branch gives $e$ and its reversal gives $D$ minus that point. Changing sign of a point preserves its digits. Therefore insolubility of (1) or $R(C)\notin R(\mathcal B)$ excludes every branch. No shallow test is needed at $c=\pm2$.

For the last two coordinates only elementary symmetric functions of degrees at most four occur. With $E_j^{(i)}$ computed after omitting $a_i$,
$$
   \nu_i(ue)=u^2 E_2^{(i)}=u^2(E_2+Sa_i+a_i^2),\qquad
   \nu_i(e'+\rho e)= E_4^{(i)}+\rho^2 E_2^{(i)} .
$$
Thus the deep obstruction to (1) compares absolute traces of $(1+S)a_i$. In the shallow test $Su^2+u=1$ everywhere, and adding $u e_H a_i$ to $C_i$ changes the right side of (1) to $e_H a_i$. This recovers both [trace shortcuts](split-orbit.md) and gives the sign test when neither trace contradicts anything. See [shallow and imageTest](ClosedOrbit.lean).

The test has polynomial size in $[K:\mathbb Q]$ with the cyclotomic residue arithmetic used here. It uses two systems in the residue algebra, projections, the two rows of $D_{ij}$ and binary elimination for the mismatch images. In particular $b$ dyadic places do not entail a loop of length $2^b$. Polynomial size in the degree need not mean polynomial size in the bit length of the conductor.

## 5. A global restriction on branches, shared by different curves

There is a way to weaken the rank test even before calculating (1). Write $R_0=\prod_{i\in I_1}(1-ta_i)$ in $M$ and suppose the second orbit is $kI_1$. Let $y^2=R_0\,kR_0$ with $y\in M$. Since $R_0\equiv1\bmod4$, write $y=1+2z\bmod4$, $z\in B^H$. At deep inputs $z$ is exactly the reversal mask. At shallow inputs $A(z)=S$, and on $S=0$ the sign of the analytic branch is the one with $z=0$.

**Single symmetry.** If $k$ has odd order $l$ on $M$, multiply the conjugates of the equality. The product of the $l$ conjugates of $y$ is $\pm\prod_{j=0}^{l-1} k^j R_0$, so
$$
                    (1+k+\cdots+k^{l-1})z\in\{0,1\}.
$$
Reversing $y$ globally fixes the right side to zero. If $k$ fixes the dyadic places of $M$ individually, for example $k\in H\langle\sigma\rangle$, this sum acts as identity on the masks. The deep mask is therefore zero after normalization. In the shallow test the normalized $z$ is unique by subtraction, as in [uniqueBranch](ClosedOrbit.lean). Only torsion detection is needed for deep iteration, and only the torsion image must be allowed in the shallow test after using this $z$ and adding the known mask $z$ on $S=0$. When also $H\subset\langle\sigma\rangle$, **neither a branch rank nor a torsion rank hypothesis is needed**. The final sign obstruction still has to be proved.

**Several symmetries.** More generally let $U\le\operatorname{Gal}(M/\mathbb Q)$ have odd order, and suppose the $kR_0$ for $k\in U$ all have square ratios in $M$. This holds when the individual factors have square ratios in $K$ throughout the chosen orbits, by odd descent. Put $P_0=\prod_{k\in U}kR_0$. Then $R_0/P_0$ is square in $M$. Choose a single $v\in M$ with $v^2=R_0/P_0$. For every curve simultaneously we can take
$$
           y_k=P_0\,v\,k(v),\qquad
           z_k=(1+k)z_0,\qquad z_0=(v-1)/2\bmod2 .
$$
Indeed $P_0$ is fixed by $U$, is 1 modulo four, and $v$ is 1 modulo two. The sign choices here are permissible because either global point is available on each curve. At deep inputs $A(z_0)=0$. At shallow inputs, writing $s=\sum_{i\in I_1} a_i\bmod2$,
$$
                     A(z_0)=s+\sum_{k\in U}k(s)
$$
by expanding $R_0/P_0$ modulo eight. Thus the different curves cannot choose their branch masks independently.

For example, at deep inputs impose $R_k(0,(1+k)z_0)\in R_k(\mathcal T)$ simultaneously for all the chosen $k$, with $R_k$ the mismatch map of that curve. If this intersection forces $(1+k_*)z_0$ constant for one target curve, torsion detection and the final deep obstruction on that curve suffice. The auxiliary curves do not themselves need successful branch or torsion rank tests. These are linear constraints on **one** vector of $b$ bits regardless of the number of curves. At depth two use the same substitution for $z_k$ in the shallow equations, with the known reversal mask on the zero support of $S_k$. All the equations stay affine over the binary field. This joint test is a deduction on paper. The benchmark below uses the more restrictive individual rank test.

## 6. Verification and limits

Run `python3 -B closed-orbit.py` with SymPy and assertions enabled. [The output](closed-orbit.txt) records the two ranks and the mismatch counts for one choice divided by $h$. When there are other choices the program checks nonmembership in the entire image. A count by itself is insufficient. A trace entry means (1) failed, AS means the shallow equation in $B^H$ failed, and a dash means no shallow test applies.

* The 25 previous deep counts, including all four second-digit counts, match [the independent power-basis audit](audit-orbit-descent.txt). The shallow counts belong to the corresponding lists, with the same three insoluble equations.
* In the 15 [split checks](audit-split-orbit.txt), (1) fails exactly as predicted by the direct trace tests. This includes $641$ where the old choice of nontrivial odd subgroup inside the doubling group is impossible.
* All 40 curve cases in the [composite test](audit-composite-orbit.txt) are excluded again, here using the smaller $H$ for digit recovery. The programs share cyclotomic and binary arithmetic. The [character audit](audit-orbit-rank.txt) separately checks the arithmetic rank calculation on positives and negative controls.

The test starts after the initial square-ratio step. The reductions to that step and the $Q\equiv2\bmod4$ cases must be checked separately. See the linked papers. [check-closed.sh](check-closed.sh) takes the same arguments as [check-orbit.sh](check-orbit.sh) and its build directory as argument twelve. [Checks](closed-checks.txt) and [kernel replay](closed-kernel.txt) cover selected identities, derivative independence, finite-group steps, denominator bounds, iteration and finite screens. The Picard and class-field arguments, their application to the Lucas sequences, the joint constraint and the complete computational certificates remain outside the formalization.

The main missing uniform steps are finding usable projected global classes when the index-prime decomposition groups have small intersection, and proving nonvanishing of the final obstruction as the conductor varies. The method also needs a suitable odd subgroup. The local calculation does not supply any of these global facts.
