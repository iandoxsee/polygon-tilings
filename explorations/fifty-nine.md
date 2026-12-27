# What changes at 59 split contacts?

**Follow-up.** The [exceptional line search](seams.md) proposes a stronger bound of 62. The earlier counts below explain the constraints behind the search.

**Proposed conditional result.** Suppose an equilateral triangle of side 80 is tiled by 160 copies of the 5–7–8 triangle, with exactly 59 split contacts. Then each board side consists of eight 5s and five 8s. The construction below identifies disjoint patches containing **at least 114 and at most 140 tiles** in total. The rest consist of **10 to 23 pairs**, each matched along a whole 7. No existence claim is made.

![An example of building a patch from a row of three 7s](patches.svg)

We use the notation and signed block inequalities of [the contact bound](contacts.md) and the [58-split patch argument](patches.md). The distinction between a tile's sign σ and the sign of an edge matters. The 5 and 8 edges have sign σ. The 7 has the opposite sign. The tile's parity is that of its 5 and 8 edges, opposite to that of its 7.

## A boundary test through 60 splits

Write a board side as (i,j,k), counting edges of lengths 5,8,7. We have i,j ≥ 1 by the boundary angle count in the contact note, since no boundary junction can contain two α angles or two β angles, and 5i+8j+7k = 80. Let I,J,K be totals for the three sides. Odd blocks need at least 38 splits and even blocks need at least

    ceil(max(10x+9y, 2x+13y)/7),    x = 26−I,   y = 26−J.

There is also a parity check. The 480 tile edges comprise the boundary edges plus s+2 edges for each internal block with s splits. Thus the number of splits has the parity of I+J+K. The [finite check](fifty-nine.js) leaves just these possibilities through 60, up to permuting sides.

| Splits | First side | Second side | Third side |
|---|---|---|---|
| 58 or 60 | (5,6,1) | (8,5,0) | (8,5,0) |
| 59 | (8,5,0) | (8,5,0) | (8,5,0) |

## The split blocks at 59

Both bounds are now tight. As at 58, the odd blocks with splits are types A,B,C,D and have total triple (14,14,26). Even blocks have total triple (2,11,14) and attain 7s = 2x+13y. The first note's estimate gives 5|x|+|y| ≤ 7 in this equality case. Checking those integers gives the following list. All entries of each sign are on the same side of the interface.

| Type | (x,y,z) | Positive edges | Negative edges | Splits |
|---|---|---|---|---:|
| A | (1,2,3) | 5,8,8 | 7,7,7 | 4 |
| E | (−2,3,2) | three 8s | two 5s and two 7s | 5 |
| F | (−1,5,5) | five 8s | one 5 and five 7s | 9 |
| G | (0,7,8) | seven 8s | eight 7s | 13 |

Every positive 7 must match a whole 7, since it occurs on neither boundary nor split block. Likewise every negative 5 of odd parity and every negative 8 of even parity matches whole. These facts replace the stronger restriction on negative 5s at 58.

**The negative 7s on each block are consecutive.** Only E and F need checking. Where a negative 5 meets a negative 7 on the same side of a straight block, the 5 cannot have its β end at the joint. Otherwise the 7 must present α since two β angles cannot occur there. The gap would be one 60° corner, by irrationality and α+β = 120°. But the other edge of the tile presenting β is a positive 7, which cannot match the 5 or 8 at that 60° corner. Hence the 5 presents its 60° end. One 5 cannot do that at both ends. If two 5s separate the 7s, their inward ends would both present β, also impossible.

## Counting disjoint patches

Consecutive negative 7s start a row of positive-σ tiles. As in [the earlier row argument](patches.md#2-a-row-forces-the-next-row), the gap tile at each joint has negative σ. Its 5 and 8 have the same parity. At least one is forced to match whole by the sign restrictions just proved. This fixes the other match as well, since the two incident edges facing it are one 5 and one 8. The positive 7 of the gap tile matches whole, starting the next row. There is no boundary loss here. Thus q consecutive 7s give q² tiles, disjoint across blocks by [the backward trace](patches.md#3-why-patches-cannot-double-count-tiles).

Odd blocks contribute 74, 80, 86 or 88 patch tiles. Even blocks give just three possible totals.

| Even split blocks | Calculation | Patch tiles |
|---|---|---:|
| Four A and one E | 4·9 + 4 | 40 |
| Three A and one F | 3·9 + 25 | 52 |
| Two A and one G | 2·9 + 64 | 82 |

## Why G cannot occur

With G there is room only for the smallest odd total, 74, since 82+80 > 160. This requires eight A and two B on the odd blocks. There would be exactly four tiles outside the patches. All 7s on split blocks are patch bases, and all whole 7 matches in the patches are internal to them. Hence the four outside tiles form two pairs matched on 7. Each such pair has opposite σ and the same tile parity.

Each odd B block contains a negative 8. The two tiles carrying these edges have negative σ and odd tile parity. They are outside the patches, since all negative-σ patch tiles match their 5 and 8 whole. Thus **all four outside tiles have odd tile parity**.

Consequently every positive 8 of even parity is in a patch based on an odd block, hence in a patch of size q = 1 or 3. Such a patch can expose at most q positive 8s. Of the q(q+1)/2 positive-σ tiles, q(q−1)/2 have their 8 matched to a negative-σ gap tile inside the patch.

We count where a line of these 8s can stop. Write γ for 60°. The γ end of each 8 has an incident positive 5 of even parity on the same tile. Call it a break if that 5 belongs to a split block. There are at most **two breaks in the entire board**, since the only even split blocks are two A and one G, and only A has a positive 5. Different 8s use different such 5s.

### Following the 8s along the board boundary

Start from a boundary 8 and follow it to its γ end. Suppose this is neither a board corner nor a break. The positive 5 matches whole to a negative 5. Its tile has negative σ and even tile parity, so is a gap tile inside a patch. It cannot present γ here. A gap tile's γ vertex lies between two consecutive 7s of a row. The line through those 7s has segments on both sides of the vertex, and all 7s are internal, so the vertex cannot lie on the boundary of the convex board.

The other end angle on a 5 is β. This leaves α to fill the half-plane, necessarily as a single corner by irrationality. The gap tile's positive 7 matches a whole 7 of the tile presenting α. Its remaining boundary edge is therefore an 8, traversed from α to γ. Both boundary 8s are in the same patch because the 5 and 7 matches of a gap tile are internal to that patch.

Continue in the same direction. Each chain uses at most three 8s, since they are all exposed by one patch. The successor is unique and at most one edge can precede each edge. These chains cannot cycle on a straight board side. The fifteen boundary 8s therefore need at least five terminal ends. Only three can be at the corners, each of which presents one 5 and one 8. Thus both breaks are needed on the boundary.

### The seven 8s along G

Now look at the seven positive 8s on G. None of them can use a break. At an internal joint the two presented angles are α or γ. Two α angles are impossible. Two γ angles would require one more γ tile whose negative 8 of even parity must match whole, but the exposed rays are both 5s. Hence the joint is α with γ and one β gap. The 5 at the γ end matches whole, and the gap tile's positive 7 matches the whole 7 at the α end. As on the boundary this connects the two 8s inside one patch.

All seven would therefore be exposed by the same patch, which can expose at most three. This rules out G.

## What remains

The surviving totals lie between 74+40 = 114 and 88+52 = 140. Every whole 7 match in a patch is internal and every 7 in a split block belongs to a patch. With no boundary 7s the remaining tiles pair off across their 7s.

Run `node explorations/fifty-nine.js` from the repository root to check the boundary lists, equality types and numerical totals. The propagation of matches, disjointness and exclusion of G are geometric arguments for independent review. The count does not rule out 59 splits or decide the tiling problem.
