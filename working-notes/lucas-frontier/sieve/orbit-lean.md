# Lean on odd orbits and the relative class group

The key question in [the higher-genus proof](orbits.md) is why a class invisible to all the tests cannot reappear after another halving. The answer combines two facts. Digits must separate the classes that move under the automorphism. The branch labels of any fixed point must give differences in exactly that part of the square-class group. The Lean files verify the group-theoretic implications of these statements, including the transfer from unit indices to the class group.

![Two odd cycles with equal averaged labels](orbits.svg)

## 1. Why the two odd orbits work

Write square classes additively. The labels $a_{b,i}$ have two rows $b$ and $r$ cyclic positions in each row. A change of the branch at infinity can translate every label by the same amount. [OrbitSymmetry](OrbitSymmetry.lean) assumes only
$$
 s(a_{b,i}-a_{c,j})=a_{b,i+1}-a_{c,j+1}
$$
and that the total sum is zero. Here $s^r=1$, $r$ is odd, and every label has order dividing two.

Let $N=1+s+\cdots+s^{r-1}$. In each row, the quantities $N(a_{b,i+1}-a_{b,i})$ are equal by equivariance. Summing them telescopes to zero. Since $r$ is odd they must each vanish. Thus the projected labels $Na_{b,i}$ are constant along each row. The total sum makes the two constants equal. This proves `labels_moving`, namely $N(a_{b,i}-a_{c,j})=0$ for all pairs. At a fixed prime the valuation parity of each difference is therefore zero by `fixed_place`. A single fixed branch can constitute the second row by repeating its label $r$ times.

A useful stress test appears in [MovingChecks](MovingChecks.lean). Two even cycles can carry distinct constant labels with zero total sum. Thus this particular fixed-label argument genuinely uses oddness.

## 2. Why a relative rank is enough

[RelativeIndex](RelativeIndex.lean) and [ProjectedDigits](ProjectedDigits.lean) work with the following abstract arithmetic data.

| Symbol | Intended group |
|---|---|
| $U$ | Unit square classes upstairs |
| $V$ | Square classes with even valuations everywhere upstairs |
| $S$ | Span in $U$ of the projected circular units |
| $A,A_0$ | Two-primary parts of units modulo circular units upstairs and downstairs |
| $B,B_0$ | Two-primary parts of the corresponding ordinary class groups |
| $Y$ | $A/2A$ |

If $\tau$ acts on $U$, the count $|U|\le |L(S)|\,|\ker(1-\tau)|$ together with $S\subseteq(1-\tau)U$ gives equality of these subgroups and digit injectivity on $S$. For example, when $|U|=2^{81}$ and at least $2^3$ classes are fixed, a projected digit rank of 78 suffices. The theorem `rank_by_dimensions` converts the dimension bounds to the count.

The quotient $Y$ therefore sees no differences. Since $r$ is odd, every element of $A$ agrees modulo doubles with its orbit sum, hence with an element from $A_0$. Surjectivity modulo doubles lifts to surjectivity on $A$ by iteration because some power of two kills $A$. Consequently $|A|\le|A_0|$.

The only numerical index input to the next step is
$$
 |B|\,|A_0|\le |A|\,|B_0|.
$$
It holds in particular when the two unit indices equal the corresponding class numbers on their two-primary parts, or when both have the same extra factor. This comparison must be established for the fields in use. It gives $|B|\le |B_0|$. The norm after extension is odd multiplication on $B_0$, hence the norm is surjective and therefore injective. A moving square class maps to zero in $B$ because its ideal class has norm zero. Removing the ideal contribution leaves a unit class. The weighted sum identity in `weighted` writes it as a difference of units. Hence a zero digit forces the original class to vanish. This is `relative_kernel`.

## 3. Staying fixed during descent

[OrbitDescent](OrbitDescent.lean) combines the scalar criterion with the labels. If the Kummer kernel consists of doubles, a fixed point $x$ with zero digits has some half $y$. For $r=2k+1$ an explicit fixed half is
$$
 z=\sum_{i=0}^{r-1}\tau^i y-kx.
$$
The separate uniqueness lemmas use the two-torsion label model. The descent itself only needs existence.

In `orbit_descent` the local condition $R(n)$ means depth $n+1$ with a prescribed leading direction. The global fixed half and the prescribed local half can differ only by local two-torsion. If the obstruction detects every such nonzero discrepancy they agree, so the depth drops. At depth one the proof allows either failure of local divisibility or a local half whose obstruction lies outside the two-torsion image. This induction covers all natural depths.

## A separate lemma about all quartets

[GramRectangles](GramRectangles.lean) proves that a symmetric group-invariant matrix over an additive group of exponent two has off-diagonal entries $C+\chi(i)+\chi(j)$ for a character $\chi$ if every rectangle on four distinct indices sums to zero. The only size requirement is that one can avoid any three indices. This verifies the character reduction in the simultaneous quartet strategy, leaving the trace representation, rank lower bound and numerical mask identities to separate arguments.

[ShallowTrace](ShallowTrace.lean) proves the binary-choice elimination of [the shallow argument](shallow.md) for any commutative ring with a Frobenius-invariant additive trace. The three rational identities and binary equations are explicit hypotheses.

## Verification and limits

Run `bash verify_orbit_lean.sh` in this directory with the repository's Lean 4.24.0 and mathlib project in `../../lean`. For an already built matching mathlib on `LEAN_PATH` and matching Lean on `PATH`, set `LUCAS_PREBUILT=1`. [Recorded output](orbit-lean.txt) prints axiom checks and the main hypotheses.

The arithmetic realization of these groups, the unit and class number formulae, the Kummer kernel and equivariance, local tangent and obstruction computations, and the reduction to an initial fixed point with the prescribed direction remain outside this formalization. No universal Lucas index is certified by these abstract lemmas alone.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization and writing.
