# Forcing both tests by joining sign-certified quartets

[Previous sign test](zero-window.md) · [Period argument for global division](unit-defect-progress.md) · [Composite application](composite-pairs.md) · [Lean](SignGraph.lean) · [Graph audit](audit-sign-graph.txt)

**Paper theorem with partial Lean verification.** Fix two roots. Every sign test that works on a quartet containing these roots gives a connection between the other two labels. If a counterexample exists, that connection forces equality of two trace vectors. Enough connections contradict a dimension bound. We can even discard every quartet used to prove the dimension bound when building the connections.

The general result is a sufficient condition. The unresolved task is to prove a bound on the number of connected components from arithmetic alone. We do not assume that the sign test works for a particular label with a known nonzero terminal vector.

## 1. Joint theorem

Use the [five centers and arithmetic setup](zero-window.md#1-setup) with prime $p>30$, $p\equiv 5\bmod 12$, real Galois group $G$, doubling subgroup $D$ of order $f\ge9$, and $r=[G:D]>1$. Write $x_i$ for the reduced root in the binary algebra $B$ and $\operatorname{tr}$ for componentwise absolute trace. Assume the starting square ratios and within-orbit alignment at depth at least three. For the full Lucas application also supply the other coefficient row and the shallow exclusions of the earlier argument. All prime examples here have even $r$.

At each center use the following graph.

* Fix labels $1,2$. Take all remaining labels as vertices, partitioned by cosets of $D$. Join $c,e$ only in the same part. Their two aligned roots and those of the fixed pair give the required global product even when the parts differ.
* Accept an edge if the quartet $(1,2,c,e)$ admits global division of formal points and its sign observations separate local 2-torsion modulo the diagonal. See §3 for a concrete test. We may use **any subset** of these edges.
* Let $b$ be the number of connected components minus $r$, counting isolated vertices. Let $s$ be the binary rank of the vectors
$$
   M_j=\operatorname{tr}((x_1+x_2)(x_j+x_{2j}))
$$
over labels $j$ with $1,2,j,2j$ distinct.

**The first terminal vectors on the accepted edges have rank at least $s-b$.** In particular $b<s$ guarantees a single quartet passing both tests, regardless of the norm operator. Under full circular digit rank, $b\le r-2$ suffices. Section 2 gives the same bound with some rank defects.

**Proof.** Put $v(c)=\operatorname{tr}((x_1+x_2)x_c)$. An edge has first terminal vector $v(c)+v(e)$. Add exactly $b$ auxiliary edges within parts to connect each part. No arithmetic assertion about them is required. Every valid $j,2j$ now has a path. Summing the edge vectors on this path gives $M_j$, because every internal term occurs twice. The augmented edge span contains the paired span and adding $b$ vectors raised the rank by at most $b$. This proves the claim. In particular, any spanning forest of the accepted graph suffices.

On an accepted edge with nonzero terminal vector, a hypothetical failure would supply a global lift at some depth. The [arbitrary-depth obstruction](ZeroSign.lean) rules this out. The local depth-one calculation can be checked directly. With $u=-X/Y$ on $Y^2=X(X-R)(X-T)$ one has
$$
 Xu^2=1+(R+T)u^2-RTu^2/X.
$$
At depth one $u=2w$, $\bar w=1$, $v_2(X)=-2$. The two normalized coordinates modulo eight are $1+4(R+T)$ and $1+4T$. Their bits are the claimed first and second traces. This step uses the prescribed formal branch. Its globality follows by the sign induction.

**Cut formulation.** Any failure of simultaneous detection with $s\ge r-1$ forces at least $2r-1$ components. For example, it suffices that in each part of size $m$ every vertex has at least $\lfloor m/2\rfloor$ neighbors. Indeed if a part disconnects, every edge across a cut isolating a smallest component must fail or have been discarded. A vertex on that side loses at least $\lceil m/2\rceil$ potential neighbors, with the **same** side lost by every vertex of that component. Bounding the number of exceptional paired labels alone is no longer necessary.

## 2. Preserving the terminal rank with missing unit digits

At infinity $s=r-1$ unconditionally. At a finite center full circular rank gives $s\ge r-1$ by the [paired calculation](zero-window.md#how-many-independent-terminal-vectors-survive). Here are two extensions. Write $L$ for the span in $B$ of the circular digits, including the digit of $-1$, and $\delta=\operatorname{codim} L$.

1. Always $s\ge r-1-\delta$ under $f\ge9$.
2. If $(1+\sigma_2^k)B\subset L$ for some positive $k$ and
$$
                         f/\gcd(f,4k)>4 ,
$$
then $s\ge r-1$ without the loss. For $\delta>0$ some such inclusion holds with $k\le 2^\delta-1$ by the translation action on the dual of $L^\perp$ and the orbit of an evaluation functional in the normal basis. Indeed these evaluations are nonzero by transitivity and separate points, and all translations commute. The numerical inequality still needs checking.

**Proof.** Include all $j$ temporarily. The first vectors are $\operatorname{tr}(h x_j)$ with $h=x_1^2+\sqrt{x_1}$. Any annihilating mask $z\in B^{\sigma_2}$ makes $zh$ orthogonal to the root differences. For $a=2$ at even centers and $a=3$ at odd centers those differences span $(1+\sigma_a)L$ by the [sine identities](terminal-trace.md#the-span-bound). By the trace adjoint and invariance of $L$ we get
$$
                       w=(1+\sigma_a)(zh)\in L^\perp.
$$
At a place where $z=1$ put $t=\bar\eta_1$ and $\epsilon=(\sigma_a z)_v$. Then $w_v^2=u^4+u$ where
$$
 u=x_1+\epsilon x_a=F(t).
$$
For $\epsilon=0$ this is a degree-one reciprocal. For $\epsilon=1$ the even case gives $1/t+1/t^2$ and the odd case gives $t^3/((1+t)(1+t^3+t))$. All are nonconstant rational functions over the binary field with fibers of size at most four. If $w_v=0$ then $u$ lies in $\mathbb F_4$, forcing $t$ to have degree at most eight. But its degree is $f$. So $z\mapsto w$ is injective and the annihilator has dimension at most $\delta$.

For assertion 2 the inclusion implies that $\sigma_2^k$ fixes $w$ by adjointness. Thus $S=\mathrm{Frob}^k$ fixes $u^4+u$ at our place. Then $Su+u\in\mathbb F_4$, so $S^4u=u$ by summing the four increments. The $S^4$ orbit of $t$ lies in one fiber of $F$, contradicting the numerical inequality. Hence the annihilator vanishes. As before, removing $1,2,2^{-1}$ costs at most one dimension since their vectors are zero and two equal vectors. This proves both bounds.

These rank statements alone do not imply that the starting ratios are squares. [The deficient-signature argument](unit-defect-progress.md) supplies separate hypotheses for that step and for global division. Its period subgroup acts on a signature space. The inclusion in this section concerns the digit space. The computations check both.

## 3. Testing edges from vertex data

Use the [one-coordinate test](zero-window.md#2-a-real-test-independent-of-h). At vertex $c$ let $A_c,B_c$ be the digits of the differences from roots 1 and 2, oriented anchor minus spectator. Individual differences may have odd valuation at the conductor prime. We apply reciprocity only to the even-valuation products. With $R,T$ as before the first-coordinate digit of masked torsion is
$$
  x(L(R)+L(T))+yL(R)
  = ((x+y)A_c+xB_c)+(xA_e+(x+y)B_e).
$$
Thus we can store two tables of linear observations per vertex. The edge calculation uses only sums, a restriction to real places where $R,T>0$, and binary elimination. Swapping endpoints interchanges the two mask coefficients $x+y,x$, which preserves rank.

For full rank take single-sign unit probes. In the deficient cases we use units negative exactly at two embeddings in the same seventh-power coset. These exist by the [period check](unit-defect-progress.md#tests-with-genuine-signature-and-digit-defects). Pair each embedding against a fixed one in its coset by trace reciprocity. On the allowed real positions take all differences within that coset, equivalently quotient out the constant word on each restricted coset. The anchor embedding itself need not be allowed, since its contribution cancels. This step makes no claim that an arbitrary residue digit lifts to a unit. We also require two least-root labels per coset for global division. For the general graph the vertices need not give doubling-paired quartets, so we check this condition directly on each edge.

## 4. A second obstruction for paired quartets

With $x=x_1$, $y=x_j$, the second terminal vector for $(1,2,j,2j)$ simplifies to
$$
 \operatorname{tr}((y+x^2)(x+y^2))
      =\operatorname{tr}(x^3+y^3)=g+\sigma_j g,\quad g=\operatorname{tr}(x^3).
$$
The cross terms cancel by Frobenius. If $g$ is nonconstant, at least half the labels work, since the stabilizer is proper. Every excluded label lies in $D$ and fixes $g$. At infinity $g=t_1+t_3$ in the orbit-sum basis $t_i=\operatorname{tr}(\bar\eta_i)$. When $r$ is even, 3 is outside $D$ by the congruence on $p$ and quadratic reciprocity. Thus for $r>2$ at most two cosets stabilize the two-element support, leaving at least $|G|-2f$ successful labels. This conclusion requires no signature assumption. The argument need not help when $g$ is constant.

## 5. Computations and proof boundary

The [graph script](audit-sign-graph.py) constructs a forest before using any terminal data. It deliberately forbids $e=2c$ and $c=2e$ up to sign. It subsequently computes the actual terminal ranks of the accepted edges. The infinity and both even centers share sign data, since the four denominator signs have even parity and the constant denominator digits cancel. We recompute their different terminal values.

| Prime | $f$ | $r$ | Circular digit defect | Maximum $b$ over centers | Minimum observed terminal rank on forest |
|---:|---:|---:|---:|---:|---:|
|41|10|2|0|0|1|
|113|14|4|3|1|3|
|137|34|2|0|0|1|
|521|130|2|0|0|1|
|953|34|14|3|0|13|
|1601|200|4|0|0|3|
|1889|236|4|0|0|3|
|2297|574|2|3|0|1|

At 953 and 2297 the period test of §2 gives orbit sizes 17 and 41 respectively. At 113 it gives only one. There we compute $s$ separately, obtaining 3 at infinity and 4 at the finite centers. The one excess component occurs at $-1$, where $s-b=3$ and the observed rank is 4. See the [full log](audit-sign-graph.txt). At 953 the graph uses 26 independent mask conditions per edge. The graph theorem puts no fixed cap on their number.

For these examples the paper argument, subject to the [earlier arithmetic inputs](zero-window.md#1-setup), gives an odd primitive prime of odd multiplicity for every admissible Lucas pair at $2^a p^b$, $a\ge0$, $b\ge1$. This follows at $p,2p$ from the five centers and the separate $Q\equiv2\bmod4$ proof. [Power descent](PowerDescent.lean) gives all the exponents. Some families were already known. The [composite extension](composite-pairs.md) adds arbitrary powers of 3 when $p=1601,1889$.

Independent checks include the [direct deficient-rank test](audit-defect-arcs.py) using unrestricted combinations of unit probes on different quartets, and a [field calculation](audit-pair-fields.py) of the three ranks at 113 and the six composite terminal values. The latter uses an irreducible factor of the cyclotomic polynomial and actual conjugates in the residue field. Its [packed bits](audit-pair-fields.txt) refer to field components, while the other scripts use orbit sums as a basis. Nonvanishing and rank are invariant. The field calculation reuses polynomial utilities from [audit-many.py](audit-many.py).

[SignGraph.lean](SignGraph.lean) verifies the joint existence implication by encoding each distinct binary functional on the paired span by its values on the auxiliary edges if all good edges vanished. It also checks the two trace identities, the path and vertex formulas, the half-count bound, and the Frobenius period argument given the fiber size. [DefectArcs.lean](DefectArcs.lean) checks the small slopes in the separate period argument. Run [check-sign-graph.sh](check-sign-graph.sh) with the fifteen arguments of [check-zero.sh](check-zero.sh) and that script's output directory as argument sixteen. See the [Lean log](sign-graph-checks.txt) and [kernel replay](sign-graph-kernel.txt).

The graph arithmetic, interpretation of masks, global class and curve steps, and assembly of the Lucas theorem are paper proofs. The graph tables are Python checks. The remaining sign problem can be stated as a cut problem. Can the real observations miss every edge across enough disjoint parts to leave at least $s$ extra components? The experiments give no universal bound. Ordinary class number, the unit hypotheses and general composite supports remain further obstacles.
