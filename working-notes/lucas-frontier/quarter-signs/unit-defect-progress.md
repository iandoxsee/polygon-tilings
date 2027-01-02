# Global division with a deficient signature matrix

[Paired quartets](zero-window.md) · [Reciprocity](orbit-ambiguity.md#2-reciprocity-with-extra-variables) · [Small slope check](DefectArcs.lean)

This paper criterion replaces the full circular digit rank hypothesis in the initial square and global division steps of the paired-quartet method. It still requires **odd ordinary class number** and a period condition. Synchronization and terminal nonvanishing are separate tests.

Use the prime-conductor notation of [the paired argument](zero-window.md). Let $D_s$ be the binary orthogonal complement of the signatures of the circular units, and take $H\le G$ fixing every vector in $D_s$ under translation. We allow $D_s\ne0$. If $\delta=\dim D_s$, we can take $[G:H]\le 2^\delta$ because the translates of the identity evaluation functional belong to the dual space, and an element stabilizing that functional stabilizes all translates by commutativity. Evaluations separate vectors.

Assume the ordinary class number of $K$ is odd and $|H|\ge3$. A sufficient certificate for oddness is rank $d$ for the **combined** circular columns (digit, real signs), by Dirichlet and the prime circular-unit index formula. Neither projection has to be injective in this certificate. By reciprocity any square class with even finite valuations and zero digit has signature in $D_s$. If it is totally positive it vanishes by ordinary class field theory, since its extension is unramified at finite places and split at infinity.

## Initial square classes

For $Q\not\equiv2\bmod4$ use the adjusted classes $U_i=B_i/(\delta_0\lambda_i(-\pi_i)^e)$ of [the valuation calculation](individual-collapse.md#2-arithmetic-input), writing $\delta_0$ for its scalar sign. Their valuations are even and digits zero. The negative signs of $U_1$ are an interval in $1,\ldots,d$ or its complement. Indeed both $B_1$ and $\lambda_1$ are affine in the ordered real traces and $\pi_1$ is totally positive.

Such an interval cannot be $H$-invariant unless empty or full. Choose a generator $h$ of $H$ and lift it modulo $p$. Neither $h^2$ nor $h^4$ equals 1. Invariance up to sign makes the sums of second and fourth powers on $(a,b]$ vanish modulo $p$. Hence
$$
 F(a)=F(b),\qquad (3a^2+3a-1)F(a)=(3b^2+3b-1)F(b),
 \qquad F(u)=u(u+1)(2u+1)
$$
by the two power sums. If $F(a)\ne0$, $(b-a)(a+b+1)=0$ forces $a=b$ in $0\le a\le b\le d$. Otherwise both endpoints are in $\{0,d\}$. Constant negative signs are impossible since the sine unit for a primitive root lifted odd has norm $-1$ by Gauss's lemma. Thus all $U_i$ are squares. The initial square ratios and cyclic alignment now follow as in [the original descent](recursive-norm.md#2-from-a-failure-to-a-single-aligned-orbit). The separate $Q\equiv2\bmod4$ row is unchanged.

## Global division on one quartet

Label a real embedding by the least of the three cubic roots $0,R,T$. Suppose **each coset of $H$ sees at least two different labels**. Every global point in the first formal neighborhoods then admits a global half. Indeed its first two Kummer coordinates have even valuations and zero digits by [the split calculation](two-place-norm.md#2-the-iteration-with-an-arbitrary-torsion-discrepancy). Their signs $u,v$ are constant on each coset. At the least root the corresponding coordinate is positive modulo squares, including the replacement value at a branch point. The three possible relations are $u=0$, $v=0$, $u+v=0$ respectively. Any two force both signs to vanish. Ordinary oddness finishes the split Kummer test.

Consequently one may use the [dual unit probes](zero-window.md#2-a-real-test-independent-of-h) for synchronization on this quartet with no full digit rank hypothesis. One must actually exhibit the probes or prove their rank. Recovering arbitrary individual signs from digits would be unjustified here.

## Uniform coverage of every paired quartet

A sufficient size condition for the coset test simultaneously at all five centers and all valid $(1,2,j,2j)$ is
$$
                         |H|>2^{20}\sqrt p.
$$
The constant is deliberately loose. In applications one can test cosets directly instead.

By pigeonholing the residues of $mj$ for $0\le m\le\lceil\sqrt p\rceil$ on the circle, write $j=\pm A/B$ modulo $p$ with coprime positive $A,B\le2\sqrt p$. Swap pairs if needed so $A>B$. Swapping preserves both $R,T$. Validity implies $A\ge3$. After relabeling, a coset to test has angles
$$
              (At,2At,Bt,2Bt),\qquad t=n/p,
$$
where $n$ runs through a multiplicative coset $C$ upstairs in $\mathbb F_p^\times$ of size $2|H|$. Angles are folded by distance to the nearest integer, so smaller folded angles give larger original real traces.

For any circle tent $w(t)=\max(0,1-\|t-c\|/\rho)$ with $0<\rho<1/2$, the absolute Fourier coefficients sum to one by triangular convolution. The sum remains at most one for products of such tents at integer multiples of $t$. For any resulting weight $W$,
$$
 \left|\sum_{n\in C} W(n/p)-\frac{|C|}{p}\sum_{n=0}^{p-1}W(n/p)\right|\le\sqrt p .
$$
Indeed the nonconstant additive sums over $C$ are bounded by $\sqrt p$ by expanding its indicator in multiplicative characters and applying the Gauss sum formula. Frequencies divisible by $p$ cancel exactly.

For $A\ge13$ use $s=A$ and $s=A+B$ in turn. Multiply the tent in $st$ of center 0 and radius $1/512$ by the tent in $Bt$ of center $12/256$ and radius $35/1024$. On its positive set $13/1024<\|Bt\|<83/1024$, with $Bt$ on the positive side, and $\|st\|<1/512$. For $s=A$, the four folded angles satisfy $x<2x<y<2y$ where $x=\|At\|$, $y=\|Bt\|$. Hence $R,T>0$. For $s=A+B$ we have $|x-y|<1/512$, so $x<2y$ and $y<2x$, giving $T<0$. In both cases all four angles are less than $1/6$, so finite-center transformations preserve both product signs. Thus the least labels differ.

To see that each weight hits $C$, take the grid points $m/s$ with $Bm\bmod s$ between $s/64$ and $5s/64$ inclusive. There are at least $s/32$ such points by coprimality and interval length for $s\ge16$, and by the residue 1 for $13\le s\le15$. Within distance $1/(1024s)$ of each, the weight is at least $(1/2)(1/18)=1/36$. These disjoint arcs each contain at least $p/(1024s)$ grid points of denominator $p$ since $s\le4\sqrt p$ and the size condition forces $\sqrt p>2^{21}$. The mean is at least $1/(32\cdot1024\cdot36)$, sufficient by the Fourier estimate.

For $3\le A\le12$, [DefectArcs.lean](DefectArcs.lean) verifies two grid arcs $(i/512,(i+1)/512)$ with different least labels for every coprime pair and each center. Every folded angle stays on one linear branch, with no exchanges of order or crossings of $1/6,1/3$ on either arc. The latter thresholds are the only poles inside the original range. The sign bits of $R,T,R-T$ are the two comparison bits in each matching added modulo two, with the same flip on all three bits for an odd number of negative denominators. Counting positive denominators gives the same parity. The least root is 0 for $R,T>0$, is $R$ for $R<0,R-T<0$, and is $T$ otherwise. A tent centered on either arc of radius $1/1024$ has grid mean at least $1/4096$ by counting the central half, so both arcs hit $C$.

Only the small-slope finite check is formalized here. It uses Lean 4.34.1 with `decide +kernel` and no axioms. No density assertion about the hypotheses or uniform sign-probe rank is implied.

## Tests with genuine signature and digit defects

[Direct audit](audit-defect-arcs.py) · [Output](audit-defect-arcs.txt)

At $113,953,2297$ the signature and digit ranks each fall short by three. The combined rank is full. At all three primes the subgroup of seventh powers has the required period property. To verify it, add all pairwise differences of coordinate functionals within each coset to the circular signature rows. The rank stays unchanged. The test in the script uses one fixed anchor per coset.

For each center the checker computes the least roots directly from real order and verifies two distinct labels in each coset. To test synchronization, append to each circular signature restricted **outside** the least-0 set its trace pairings with the $2r-2$ masked torsion columns of [the dual test](zero-window.md#2-a-real-test-independent-of-h). The rank rises by exactly $2r-2$, so combinations with zero restricted signature realize all probes. The absolute trace pairing is the binary dot product on the real trace basis. The script reuses the earlier edge and terminal formulas and requires a nonzero terminal vector in one of the two coordinates. It finds $j=3$ at every center except infinity at 2297, where $j=4$ succeeds. These primes have $r=4,14,2$ respectively, even $r$ and the congruence conditions of the earlier argument. This gives the paper application at $2^a p^b$ for these primes by that argument with the two replacements above. There may be overlap with previous results. The new point is the use of a deficient matrix throughout the same paired-quartet descent. The numerical applications here use Python, outside the Lean check.
