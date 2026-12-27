# How many square sizes allow 128 independent offsets?

**Proposed computer-assisted result.** For unilateral equitransitive tilings by squares, let d be the number of independent parallel offsets, in the sense of [the parameter argument](dimensions.md). At fixed d put m = d − 1. The minimum number of distinct sizes is as follows.

| Independent offsets d | Minimum sizes |
|---|---:|
| 2–5 | 9m |
| 6–14 | 10m − 4 |
| 15–43 | 11m − 17 |
| 44–128 | 12m − 59 |

The first two ranges recover the earlier results. The lower bounds continue beyond 128. The construction stops there. Integer lengths suffice, though clearing denominators makes them large.

![Two independent offsets in the basic strip construction](dimensions.svg)

The picture shows how the first two offsets work. To reach **128 offsets**, stack 127 strips. Choose the first strip as a reference. The other 126 have independent horizontal positions, and the two edges of the stack supply the last two offsets. The construction uses **1,465 sizes**, as counted below.

| Squares per period | Strips | Distinct sizes contributed |
|---:|---:|---:|
| 9 | 4 | 36 |
| 10 | 9 | 90 |
| 11 | 29 | 319 |
| 12 | 85 | 1,020 |
| **Total** | **127** | **1,465** |

## Why another size is sometimes unavoidable

Think of one horizontal strip with the two ends of a period identified. The [parameter bound](dimensions.md#the-obstruction) forces at least m strip orbits with only one copy of each size per horizontal period. These strips have a common circumference W. No two may share a size. Normalize W to one. Two candidate strips are incompatible if their lists of normalized sizes have any number in common.

The [checker](offsets-128.js) finds all possible normalized lists with up to eleven squares. Its order-twelve search supplies examples. The table gives the counts for each order before and after checking horizontal placement and identifying duplicate size lists. The script prints cumulative totals in the last column.

| Squares | Ordered level graphs passing the height tests | Lists |
|---|---:|---:|
| 1–8 | 0 | 0 |
| 9 | 8 | 4 |
| 10 | 34 | 17 |
| 11 | 154 | 70 |
| 12 | 586 | 241 |

Use the [level graph](dimensions.md#a-small-network-calculation) with one vertex per horizontal level and one edge per square. There are no repeated edges because the sizes are distinct. Interior levels have degree at least three by conservation of widths and the boundary levels each have degree at least two. Thus k squares have at most floor((2k+2)/3) levels. Enumerate all simple graphs on the ordered levels subject to these tests and require both a lower and a higher neighbor at every interior vertex. Solve the averaging equations with boundary heights zero and one. The solution is unique by the maximum principle. The checker uses fraction-free elimination with exact division and safe-integer checks. Keep strictly increasing heights with distinct edge lengths less than the circumference.

After scaling the heights to primitive integers, the widths are integral. [As in the earlier strip search](cylinders.md), every connected band between complete horizontal seams has one horizontal phase modulo one. Normalize each such band separately. On the cylinder fill a lowest interval from its left endpoint, using unused squares of the prescribed bottom height. At a flat level try every starting column, except for the initial translation. A single realization per normalized list suffices. The checker identifies lists by circumference and sorted sizes in the primitive scale. This is unambiguous because the gcd of the edge lengths equals the gcd of the heights, by following descending paths to level zero.

## A certificate of incompatibility

For an integer b between 10 and 12, a strip using k sizes saves at most max(0,b−k) sizes compared with b. Partition the 91 lists of orders 9 through 11 into 43 parts. The array `cover` in the checker gives the parts using zero-based indices. Within each part all pairs of lists conflict, as verified by cross multiplication. We can therefore save at most the largest saving available within each part, summed over the parts. A strip using twelve or more sizes contributes no positive saving.

* With b = 10, the sum of the maxima is 4.
* With b = 11, it is 17.
* With b = 12, it is 60, but attaining 60 is impossible. The parts containing lists 2 and 72 have unique maximum choices, those very lists. They conflict at 9/61 = 27/183. Thus at most 59 can be saved.

Take any m of the forced orbits. If their total saving compared with b per strip is at most C, their disjoint size sets require at least bm−C distinct sizes. These bounds and the minimum of nine per strip give the four linear lower bounds in the table. None requires that every strip have small order.

## Attaining each bound

The array `witness` selects four strips of order nine, nine of order ten, 29 of order eleven and 85 of order twelve. The checker verifies coverage directly on each cylinder and compares every pair for shared normalized lengths. The first m strips attain the strongest applicable bound for every m from 1 through 127.

Normalize their circumferences to one and stack them with independent horizontal shifts except for the first strip. They have disjoint size sets, so seams between them cannot join equal squares. As in [the earlier construction](dimensions.md#attaining-the-bound), use half-turns at the upper and lower edges of the entire stack. Moving their centers gives two more offsets independent of the m−1 internal shifts. Avoid finitely many alignments modulo one at the two outer seams. Every tile of a given size is equivalent under these turns and the horizontal period, since that size occurs only once in the original stack.

From the explorations directory, run `node offsets-128.js` with Node.js 18 or newer. The entire certificate is in the script.
