# One detector each for 679 and 903

[Earlier proof](paired-core.md) · [New general argument](shared-residues.md) · [Program](shared-stress.py) · [Output](shared-stress.txt)

These are alternative computer-assisted **starting comparisons** at the two original stress tests. At 903 we also obtain square comparisons in a component with a genuine obstruction, which the earlier proof did not need.

Take $K=K_N$, $A$ the whole odd subgroup of the Galois group and $T$ its Sylow 2-subgroup. Use [the notation for $U_N$](shared-residues.md). In each case a failure implies
$$
                 e_A[U_N]=0,\qquad e_A=1+\sum_{a\in A}a.
$$
The [earlier calculation](paired-core.py) now has an option to run the starting reciprocity test with all of $A$. It verifies the exclusion for $Q\equiv2\bmod4$ and otherwise zero signs and valuation parities of $x=e_A[U_N]$. At 679 the group still has order 9. At 903 it has order 63 instead of 9. This puts $x$ in the projected space of ordinary unramified characters.

## 679

By [the cubic calculation](audit25-679.md) the group $H=\langle326\rangle$ acts trivially on this space. Its $T$-fixed space has dimension two. Indeed the valuation argument at 97 works with $A$ by the same transitive cubic action. The surviving mixed cubic contributes exactly two dimensions by the even-valuation, sign and dyadic checks, with all other cubic norms zero. Odd descent identifies these fixed classes.

In the period coordinates of the first mixed cubic the vector
$$
                 (252859600,269495100,261415000)
$$
is the product of columns 2, 3, 4 and 5 in the [six-column enumeration](audit25-679.py), numbering from 1 and multiplying the numerator and denominator of each ratio. It is one of the three nontrivial survivors. Its characters above 4073 have two nonzero bits. The program uses the trace 9 of a primitive 679th root in the quadratic extension of the prime field. Hence its translates detect the two dimensions, and the stable-kernel argument proves detection on the whole moving space. This uses one prime for the Lucas screen. The earlier proof of the auxiliary unit basis is unchanged.

## 903

The [earlier arithmetic](arithmetic-903.md) kills the order-nine subgroup's moving part, so $H=G[3]$ fixes $x$. The full $T$-fixed moving space has dimension at most three. Descend to the odd field of degree 63. Positive classes with even valuations are zero by the odd class number and full signatures. On the remaining order-seven part only the seven places above 7 contribute. The moving valuations have dimension six and the three independent unit conditions leave at most three. Here the valuation module is the regular module of the order-seven quotient, so $H$ acts trivially on it.

In the degree-seven field of conductor 43 take the periods $\theta_i$ with exponent sets $3^{i+7j}$ for $0\le j<6$ and $0\le i<7$. The vector
$$
              (-79,-70,-90,-81,-35,-96,-84)
$$
has norm $7^4$, is totally positive and is square modulo four. The program verifies these by integral period multiplication, Newton identities and the 128 candidates for square roots modulo two. Its valuation parities over 7 vanish on extension to $K$ by even ramification. The class is moving by its square norm. At 79 the period homomorphism $(34,47,53,73,76,50,61)$ gives nonsquare bits $(1,0,0,1,0,1,1)$ on its shifts, of binary rank three. The homomorphism is verified on the entire multiplication table. The residue degree in $K$ is three, so the characters remain unchanged. Hence 79 detects all three dimensions and therefore the entire moving space. These classes are invisible at two.

## One shared rational residue

For each prime use $z\in\mathbb P^1(\mathbb F_\ell)$ and the three possible adjustments. Test that nonzero characters are equal within each $H$-orbit, a necessary condition since $H$ fixes $x$ and $[U_N]-x$ is $A$-invariant. Zero entries are left free. At 903 the residue field is $\mathbb F_{79}[b]/(b^3-2)$, and the character is evaluated by the finite-field norm. At 679 use the reduced traces in $\mathbb F_{4073}$.

In both cases the only surviving values of $z$ are $2,-2,\infty$ without adjustment and the center itself with adjustment. None has a zero entry, and the characters then agree across all labels. Thus the projected class splits at the chosen prime, proving the comparison. At 903 the order-seven subgroup can now be included at the start. The calculation gives no corresponding new division theorem on its Jacobian. The earlier proof uses the smaller subgroup for that part.

Run `python3 -B shared-stress.py` with SymPy and assertions enabled, beside the previous scripts. The finite screens and exhibits here rely on the cited arithmetic bounds.
