# Which two-bend ribbons tile a quadrant?

Take a path of cells with $a$ right steps, $c$ up steps and $b$ more right steps. Write $T(a,b,c)$ with the two arm lengths first. All three parameters are positive integers. Reflections and rotations are allowed, so assume $a\le b$. A bent strip of width $w$ consists of the nonnegative grid cells with $x<w$ or $y<w$.

**Proposed computer-assisted classification.** A two-bend ribbon tiles the quadrant precisely in the following cases. Each of these also tiles a bent strip.

| $(a,b,c)$ | Bent strip width | Period along each arm |
|---|---:|---:|
| $(1,b,1)$ for every $b\ge1$ | 2 | $b+3$ |
| $(1,2,2)$ | 6 | 4 |
| $(2,3,1)$ | 8 | 7 |
| $(2,3,2)$ | 4 | 4 |

For the original question with the **last arm and middle rise both equal to two**, exactly the first-arm lengths **one and three** tile a quadrant. The [bottom-row obstruction](README.md) still excludes all rectangles, half-strips and proper integer enlargements for every two-bend ribbon.

![Periodic bent strips for the three exceptional triples. Both arms continue beyond the displayed square.](bends.svg)

The implication from bent strip to quadrant is the layer construction in [Raychev, Proposition 3.1](https://arxiv.org/abs/2609.13641v1). Translate by $(kw,kw)$ for $k=0,1,\ldots$. Each quadrant cell appears in the layer numbered $\min(\lfloor x/w\rfloor,\lfloor y/w\rfloor)$. The same argument uses the two respective widths for unequal arms. Thus the exclusions below apply to all such bent strips.

## 1. Reducing unbounded parameters to a small corner

Only ask for a cover of the 25 cells in the lower left $5\times5$ corner by tiles contained in the quadrant. The tiles may protrude arbitrarily far beyond this corner. Check overlap on the **entire** tiles.

Normalize any orientation by subtracting the minima of its two coordinates. The endpoints of its three inclusive axis-parallel bars have coordinates from

$$
0,\ a,\ b,\ a+b,\ c.
$$

A translation meeting the corner has both box minima in $\{0,1,2,3,4\}$. Incidence with the 25 cells and overlap of any two translated bars are determined by comparisons between two listed values with offsets from 0 through 4. Hence for each pair of listed values it suffices to preserve the sign of their difference and the smaller of 5 and its absolute value.

First sort $0,a,b,a+b$. The gaps are $a,b-a,a$. Replace $a$ and $b-a$ separately by their minima with 10 and reconstruct the endpoints. Reinsert $c$ in the corresponding gap, preserving any coincidences. If a gap shrank to 10, keep an offset less than 5 from either end unchanged. If both offsets were at least 5, use the midpoint. If $c>a+b$, cap its offset beyond the last endpoint at 5. Unshortened gaps keep their original offsets. These rules preserve all of the needed comparisons, including comparisons between different orientations.

It now suffices to check

$$
1\le a\le10,\qquad a\le b\le a+10,\qquad 1\le c\le a+b+5.
$$

The positive conditions in the table are also preserved in both directions. In particular, truncation cannot create a new small parameter equal to 1, 2 or 3.

## 2. The finite test

The program [quadrant.py](quadrant.py) considers all 2,310 triples in this box. For each it generates all placements just described. From the uncovered corner cells it chooses the first in order of $(x+y,x,y)$. It tries every placement through that cell disjoint from previous tiles, keeping all occupied cells even outside the corner. Each step covers a new cell, so the depth is at most 25. Every actual quadrant tiling supplies one successful branch.

Exactly 14 representatives pass. Eleven have $a=c=1$ and $1\le b\le11$. The remaining three are the exceptional rows in the table. Passing a corner test alone does not prove existence. The following constructions supply it.

## 3. Infinite certificates

For $(1,b,1)$ put $p=b+3$. In the horizontal arm use two right-up-right copies beginning at $(1,0)$ and $(3,0)$, with first runs 1 and $b$ respectively. Repeat by $(p,0)$. In row zero these pairs cover consecutive intervals starting at 1. In row one they cover consecutive intervals starting at 2. Each combined interval has length $p$. For the vertical arm transpose the two patterns and move both down by one. They fill column zero starting at 0 and column one starting at 1. Together these cover the bent strip exactly.

For the three exceptional rows the constant `DATA` in the program lists one finite group and two groups repeated rightwards and upwards from their given positions. A code $(x,y,h,H)$ puts the lower left bounding-box corner at $(x,y)$, with first horizontal run $|h|$ and second run $a+b-|h|$. A negative sign reflects the tile vertically before translation. The code V transposes the normalized pattern.

Here is why a finite calculation certifies these infinite lists. Let $B$ be one more than the largest coordinate among all three unshifted groups, and $p$ the period. Each horizontal seed lies in $y<w$, and each vertical seed lies in $x<w$. At any $x\ge B$ only horizontal repetitions can cover a cell, and their multiplicity at $x+p$ equals that at $x$ because no unshifted copy reaches either position. The same holds vertically. The program checks all cell multiplicities on $[0,B+p)^2$, generating sufficiently many translates since their minima are nonnegative. The values of $B$ in table order after the first row are 12, 25 and 12. This proves exact coverage of the entire bent strips.

Run `python3 quadrant.py` here for both the exclusions and the periodic certificates. The question of tiling a doubly infinite straight strip or a half-plane for shapes outside the table is separate.
