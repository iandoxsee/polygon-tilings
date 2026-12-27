# At 58 splits, at least 118 tiles belong to forced patches

**Follow-up.** The [exceptional line search](seams.md) proposes a stronger bound of 62. The earlier counts below explain the constraints behind the search.

**Next case.** [At 59 splits](fifty-nine.md), the board boundary changes and the patches account for 114 to 140 tiles.

**Proposed conditional result.** Suppose 160 copies of the 5–7–8 triangle tile an equilateral triangle of side 80 with exactly **58 split contacts**, the lower bound in [the first note](contacts.md). Then at least **118 different tiles** lie in patches built from rows of parallel 7-edges. The remaining tiles form at most **21 pairs** matched on their 7-edges, with at most one unpaired tile. The patch locations and some row orientations remain free. The argument does not settle existence or treat higher split counts.

![A row of three sevens forces nine triangles, except for a possible boundary loss](patches.svg)

## 1. Equality determines the seams

Use the signed edges and internal blocks of [the split-contact proof](contacts.md). Orient each tile counterclockwise. Its 5 and 8 have the same sign σ, and its 7 has sign −σ. Opposite directions have opposite signs. On an internal block, x and y are the signed counts of 5 and 8, and z is minus the signed count of 7. Write s for the number of splits in the block. We have

    5x + 8y = 7z,    7s ≥ 10x + 9y,    7s ≥ 2x + 13y.

Let K count boundary 7-edges. The previous bound excludes K = 0 at 58 splits and gives 58 ≥ (170+4K)/3. Thus K = 1. The odd blocks have at least 38 splits, the even blocks at least 20. Equality forces equality in the first linear inequality on every odd block and in both on every even block, since the even bound used a strictly positive combination.

Here are all possibilities for blocks with splits. The lengths on each side may occur in any order consistent with the block definition.

| Type | (x,y,z) | Positive direction | Negative direction | Splits |
|---|---|---|---|---:|
| A | (1,2,3) | 5,8,8 | 7,7,7 | 4 |
| B | (3,−1,1) | 5,5,5 | 7,8 | 3 |
| C | (4,1,4) | 5,5,5,5,8 | 7,7,7,7 | 7 |
| D | (7,0,5) | seven 5s | five 7s | 10 |

Indeed the first inequality can be tight only if |x|+3|y| ≤ 7, by the estimate in the first note. Test that range with s ≥ max(0, |x|+|y|+|z|−2). For each nonzero equality case the lower bound on s is attained, so no opposite pair of the same length can be hidden on a split block. The zero case gives s = 0, a whole-edge match. Only A also attains the second bound among the split types. The [integer checker](contacts.py) verifies these short lists.

There are five even blocks of type A with splits. For odd blocks the total triple is (14,14,26). In triple arithmetic C = A+B and D = A+2B, so the total is 8A+2B. This describes the counts without subdividing any actual block. In particular, **every negative 5 and every positive 7 must be matched whole or be on the board boundary**. Boundary edges are positive and there is only one boundary 7.

## 2. A row forces the next row

Take the consecutive negative 7s on one split block, numbering q = 3, 1, 4 or 5 according to type. The q tiles on that side all have σ positive. At a joint between two successive 7s these two tiles have angles α or β. The angles filling the half-plane on their side must consist of one α, one β and one 60° angle. Indeed irrationality of α/180 and α+β = 120° force equal counts of α and β, and at least two angles of these kinds are already present.

Consequently the tiles along the row have the same orientation, with an α end meeting a β end each time. They are translates. The gap at each joint is a single 60° corner. Its tile has σ negative because its two rays face positive 5 and 8 edges. Its negative 5 must match a whole 5. Since the two abutting edges of the original tiles are a 5 and an 8, its other edge now matches the 8 as well. The opposite edge of this gap tile is a **positive 7** connecting the tips of two adjacent translates.

These q−1 new 7s are collinear and consecutive. They must match whole 7s on the far side unless they lie on the board boundary. When there are two or more, none can lie on the boundary. A supporting line of the convex board containing one would contain all of them on the boundary, contradicting K = 1. Otherwise we obtain the next row of q−1 positive-σ tiles and repeat. Each row may choose its own common orientation. All rows advance into the same half-plane by a fixed positive altitude.

This yields q+(q−1)+…+1 positive-σ tiles and (q−1)+…+1 negative-σ gap tiles, a total of q². The last single positive-σ tile can be absent if the final gap tile uses the boundary 7.

## 3. Why patches cannot double-count tiles

For any positive-σ tile reached by this process, its 7 either belongs to the starting split block or matches a gap tile in the preceding layer. These cases are disjoint. In the second case the matched gap tile is unique, and its 5 and 8 have unique whole matches to the preceding positive-σ row. Thus we can trace back deterministically, for example by always following the 5. The row number decreases at every step until we reach a unique starting block. A gap tile itself traces back by the same 5 rule. Within a patch, successive layers are separated by their distance from the base and each row uses consecutive intervals. So no tile is counted twice. The possible boundary loss occurs at most once overall.

The five even patches give 5·9 tiles before any loss. The odd patches give at least 8·9 + 2·1 since C contributes 16 instead of 9+1 and D contributes 25 instead of 9+2. The total is at least

    45 + 74 − 1 = 118.

Every tile edge of length 7 on a split block has been used. All whole matches along 7 within the patches connect two tiles of the same patch. Thus the complement pairs off across whole 7s except possibly at the single boundary 7. With at most 42 tiles left there can be at most 21 pairs.

## Replay

Run `python3 -B explorations/contacts.py` from the repository root. It checks the integer cases and the patch count. The geometry, uniqueness of the backward trace and signed-direction reduction are mathematical arguments for independent review.
