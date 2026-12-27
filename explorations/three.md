# Two rings with three lengths

**Later result.** The [projection test](balanced.md) excludes both cases marked open below, with no minimum angle assumption.

**Follow-up.** Both remaining patterns with multiplicities 3+2+2 [require an angle below 15°](acute.md).

**Proposed computer-assisted result.** Suppose a strictly convex heptagon with exactly three side lengths has two complete edge-to-edge rings of congruent copies. Allow reflections. If every length occurs at least twice, then up to rotation, reversal and renaming, its side lengths read

    AABACCB    or    AABBACC.

One further pattern **ABABABC**, having a length used just once, is impossible. Altogether this excludes **11 of 31** three-length patterns. None of the other 20 is asserted to work.

![The 12 patterns with multiplicities three, two and two, and one additional exclusion](three.svg)

The assumptions are [the same as in the four-length proof](second.md). Each tile touching the center, including at a vertex alone, must itself have a full first ring. All contacts around the vertices being tested match along whole edges. This leaves partial contacts out of scope. The motivation is [Mann's conjecture, discussed by Džuklevski](https://arxiv.org/abs/2612.06357v1).

## Counting the words

The count of 31 includes multiplicities 5+1+1, 4+2+1, 3+3+1 and 3+2+2. To reproduce the count, run this from the explorations folder with Python.

~~~python
from itertools import product
from heptagon import canonical, label
words = sorted({canonical(w) for w in product('ABC', repeat=7) if len(set(w)) == 3})
balanced = [label(w) for w in words if all(w.count(c) >= 2 for c in set(w))]
assert (len(words), len(balanced)) == (31, 12)
print(balanced)
~~~

The normalization numbers each length by its first position, minimizes over both readings and all starts, then writes letters in order of appearance. The proposed exclusion list covers ten of the twelve displayed words.

## What is checked

For each word below, start with [the first-ring relaxation](heptagon.md#the-finite-test). For each side choose a neighbor's side of the same length in either orientation. At every vertex retain the three forced corners. The remaining corners give a walk between the free length labels. Delete loops to obtain a simple path and retain its angles too. Each resulting row of interior angles sums to at most one full turn. Four different indices in one row are already impossible, because the other three interior angles sum to less than 3π. Keep the edge choices and row set as a record.

Next, for each possible central record build a list of allowable first-ring records for tiles touching the center. Reject a record from that list only if a certificate contradicts the combined angle inequalities. Require all seven central edges to have a reciprocal match on the list. This gives the joint column.

Finally test all seven vertices using the directed graph of [ordered pairs of oriented corners](second.md#the-directed-walk-in-step-3), with the following extra angle check. Include both readings of every triple in the allowable list. In a triple (a,b,c) of the center, b is the central corner. A genuine ring around this point reads

    a, b, c, t₁, …, tₖ, a, b

where the last a,b repeat the first two corners to show closure. Every triple starting from b,c is supplied by a tile that touches the center. Require a path starting at (b,c) with successive extra corners tᵢ, followed by the two closing moves appending a then b. There may be no extra corners. At each extension, add the angles of the tᵢ so far to those of a,b,c. Test this row together with the central rows. The last two moves add no angles.

It suffices to try paths with no repeated pair **before the two closing moves**. If a pair repeats, delete the intervening closed subwalk. The end state before the two closing moves is unchanged and the angle sum can only decrease. This deletion is separate from the earlier deletion in the graph of side lengths. A real configuration passes both tests, even if the two deletions keep different corners. The algorithm permits independent witnesses for different vertices and does not require a surviving path to sum to exactly 2π.

| Word | First-ring records | Joint | Walk with angles |
|---|---:|---:|---:|
| AAABBCC | 224 | 8 | 0 |
| AAABCBC | 78 | 0 | 0 |
| AAABCCB | 16 | 0 | 0 |
| AABABCC | 568 | 4 | 0 |
| AABACBC | 263 | 0 | 0 |
| AABCABC | 258 | 0 | 0 |
| AABCACB | 118 | 4 | 0 |
| AABCBCB | 1,000 | 8 | 0 |
| ABABCAC | 1,338 | 0 | 0 |
| ABABABC | 15,418 | 1,554 | 0 |
| ABACABC | 506 | 132 | 0 |
| **Total** | **19,787** | **1,710** | **0** |

These are counts of search records, including different ways of obtaining inequalities. No count measures the number of geometric realizations.

## Checking every rejection

The [C++ verifier](three.cpp) generates and checks integer weights during the run. Normalize exterior turns dᵢ in units of π, so 0 < dᵢ < 1 and Σdᵢ = 2. A row of multiplicities c requires c·d ≥ Σcᵢ − 2. In the function test, a fraction-free linear programming tableau suggests nonnegative weights on the input rows. For discovery it eliminates d₆ and tries to increase a common margin, with an additional infinitesimal margin on the strict bounds.

**Only the following certificate can produce a negative return.** Recompute the weighted coefficient vector C and weighted right side B directly from the original rows. Then B must exceed the sum of the two largest entries of C, or equal that sum with C nonconstant. In the second case moving a little mass from a smaller to a larger coefficient strictly improves any interior point, so equality is impossible too. Failure to find weights retains the record.

The positive-weight rows are also used to skip redundant work. For fixed center rows, remove them from the witness and take the intersection of the incidence masks for all remaining witness rows. Every neighbor record in that intersection fails by the very same integer combination. Earlier tested records may be retained as extra possibilities. The graph is used only for centers whose seven reciprocal tests still pass.

## Reproduce

From the repository root, with g++ and C++17, run

~~~sh
g++ -std=c++17 -O3 -fsanitize=signed-integer-overflow,shift,integer-divide-by-zero -fno-sanitize-recover=all explorations/three.cpp -o /tmp/three-rings
/tmp/three-rings
~~~

Use `/tmp/three-rings --quick` for just the ten exclusions in the 3+2+2 case. The alternating word ABABABC accounts for most of the full run. Keep assertions enabled. The mathematical reductions and implementation remain open for review.
