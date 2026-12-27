# A lower bound for split contacts in 5–8–7 tilings

**Follow-up.** The [exceptional line search](seams.md) proposes a stronger bound of 62. The earlier counts below explain the constraints behind the search.

Suppose an equilateral triangle of side 40m is tiled by 40m² copies of the triangle with sides 5,8,7 opposite α,β,60° respectively, for positive integer m. Reflections are allowed. A split contact is a point in the relative interior of one tile edge where the tiles on the opposite side change.

**Proposed result.** If K boundary edges have length 7, the number of split contacts is at least (85m+4K)/3. At m = 2 at least 58 are required. At exactly 58, [at least 118 tiles lie in forced patches](patches.md). The question of existence for 160 tiles remains open here.

## Signed directions

This uses the signed-direction approach in the [Bonfioli project](https://github.com/ElVec1o/erdos634_primes_and_N200). Measure angles in degrees. Since 2 cos α = 11/7 is rational and nonintegral, α/180 is irrational by the algebraic integer criterion. Direct each tile and the outer triangle counterclockwise and choose direction zero along one board edge. Every tile edge has direction 60u + kα for integers u,k, by propagation across shared segments. The representation is unique modulo six in u. Give the edge sign (−1)^u and parity k mod 2.

On a tile its 5 and 8 edges have the same sign σ and parity p. The 7 edge has sign −σ and parity 1−p. Indeed starting from the 60° corner along the first edge in direction zero, the next direction is 180°−α or 60°+α and the last is 240°. All boundary edges have positive sign and parity zero. Summing signed lengths cancels the interiors separately by parity. The sums Tₚ of σ over tiles of each p therefore satisfy

    13T₀ − 7T₁ = 120m,     13T₁ − 7T₀ = 0,
    T₀ = 13m,              T₁ = 7m.

## Internal blocks

Cut each straight interface only where both sides have a tile endpoint. A maximal straight interface ends at such a point, since an unbroken edge would force continuation. Each block uses whole edges along both sides. Let x and y be the signed counts of 5 and 8 edges on the block, and z the negative of the signed count of 7 edges. Then 5x+8y = 7z. The number s of splits equals the number of incident edges minus two. All inner breaks are on just one side, and a split belongs to only one supporting line since one tile is unbroken there.

We claim

    7s ≥ 10x + 9y,      7s ≥ 2x + 13y.

Indeed s ≥ |x|+|y|+|z|−2. Using |z| ≥ z, the differences between seven times this lower bound and the two right sides are at least 2|x|+6|y|−14 and 10|x|+2|y|−14 respectively. It suffices to test |x|,|y| ≤ 7 with the stated integrality condition and s ≥ 0. The first loop of `contacts.py` does so. Weighting the two bounds by 7/12 and 5/12 gives s ≥ 4z/3.

The sums of (x,y,z) on odd blocks are (7m,7m,13m), giving at least 19m splits by the first bound. If I,J,K count the boundary edges of lengths 5,8,7, the sums on even blocks are (13m−I,13m−J,7m+K). This gives at least 4(7m+K)/3 more, as claimed.

For m = 2 and K ≥ 1 this already gives 58. If K = 0, each side must have both lengths. Indeed along a side with i,j,k edges of the three lengths there are i+k occurrences of β and j+k of α. Each angle has at most i+j+k−1 possible positions since the corners are 60°, and an angle cannot repeat at a junction by irrationality and α+β = 120°. Thus i and j are positive. The only positive solution of 5i+8j = 80 is (8,5). The even sums then have x = 2 and y = 11, so 7s ≥ 147 on summing the second bound, giving at least 59 in total.

Run `python3 contacts.py` for the integer checks. Separately, an exploratory geometric search capped at 60 million nodes reached depth 138 without a decision. That run is not used in the bound.
