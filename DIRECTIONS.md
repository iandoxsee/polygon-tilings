# Five questions worth asking about tilings

These questions connect two kinds of evidence. A coordinate list shows exactly how a tiling works. A proof of completeness must explain why every possible tiling has been counted. That distinction matters especially when the answer seems to depend on a single side length or a single prime factor.

## 1. Why should the width of a domino board know about primes?

Counting domino tilings of a rectangle with fixed width gives a sequence as the length grows. Stanley’s explicit generating function packages many contributions into one denominator. A repeated root means that two formally different choices give the same root. Understanding these coincidences could explain why two simple divisibility rules emerge from a complicated product involving cosines. [Positive weights](dominoes/stanley.md) let us count the reduced factors too. Our [proposed formula](dominoes/orders.md) predicts the exact order through width 999,999 and reduces the general case to a sufficient condition on Pell factors.

[Guo and Tao](https://arxiv.org/abs/2605.28195v1) prove repetitions when the width plus one is divisible by 14 or 30. The challenge is to exclude all other coincidences. Our [combined prime-pair argument](dominoes/combined.md) rules out many at once. The [proposed density-one theorem](dominoes/one.md) handles any fixed number of prime factors, and prime tuples with bounded powers. The [mixed-order cutoff](dominoes/all-powers.md) extends this to prime tuples with all exponents simultaneously. The [new direct argument](dominoes/lift.md) would reduce every possible counterexample to a divisor of one explicit integer. The [new finite tests](dominoes/four-primes.md) handle every n with at most five prime factors up to 97, counting each prime once. Can we further restrict the possible supports of a square root when six or more small primes are present?

## 2. How soon does a heptagon fail?

A convex heptagon cannot tile the whole plane. Yet some can be surrounded by copies once. The [Heesch number question](https://arxiv.org/abs/2612.06357v1) asks how many complete rings fit before the contradiction appears. Finding a two-ring example would refute Mann’s conjecture. Ruling out two rings would identify a local reason for failure.

The [two-ring test](explorations/second.md) now leaves at most three lengths with full edge matching. With fewer lengths many more edges can match. The [walk and angle test](explorations/three.md) eliminates 11 of 31 three-length patterns. The [new projection test](explorations/balanced.md) excludes AABACCB and AABBACC too. Every remaining three-length word has a side length used just once. Can the forced pairing across that edge rule out a second ring?

## 3. Why does the count drop at nine square sizes?

Forbid two tiles from sharing a whole side of both. Require any two squares of the same size to be related by a symmetry of the entire tiling. Adding another size can help fill a gap, but every copy of that size now has to obey the same global symmetry rule. There is no obvious monotonicity.

The [counts of 31, 34 and 40](explorations/survey.md) for six, seven and eight consecutive sizes are a starting point. Requiring all sizes from 1 to 9 leaves [just 16 tilings](explorations/nine.md). The [strip table](explorations/cylinders.md) rules out sliding with every consecutive list from 1 through k for 5 ≤ k ≤ 11. Does another consecutive list ever allow sliding?

## 4. How much motion can global symmetry allow?

A single sliding seam can force all the others to move in step. Two independent offsets mean that fixing one separation still leaves a genuine choice for another. A designer can see this in a picture. A proof needs to count which pieces of the motion the symmetry group determines.

The [proposed thresholds](explorations/dimensions.md) lead to a different problem about packing lists of fractions. Each additional freely positioned strip needs a tiling of a cylinder by distinct squares. Normalize the circumference to one. How many such strips can be chosen with disjoint side-length sets for a given budget of sizes? A [search through side 23](explorations/offsets.md) finds only four possible sets and they all overlap. The [second strip test](explorations/companions.md) also rules out adding further sizes. The [strip count](explorations/offsets-128.md) gives proposed sharp minima for the number of sizes through 128 offsets. How large must the largest square be to permit three independent offsets?

## 5. Can changing just one size force uniqueness?

The answer varies sharply even when the largest size and number of sizes stay fixed. With {1,2,3,4,5,8} there are nine classes in the survey. Replace 4 by 7 and the count becomes 25. Other choices leave only a single class. Each new equation between lengths changes which contacts can line up and which rotations or reflections can survive.

[The survey chart](explorations/six-squares/comparison.svg) is a small test case for the harder problem of classifying ratios rather than individual examples. A next step is to replace one side length by a variable and track the values at which a tiling gains symmetry, disappears or becomes part of a sliding family. [Wang and Sun](https://arxiv.org/abs/2612.08705v1) provide the five-size precedent.

All results linked here are research drafts. The numerical counts and exact witnesses can be reproduced. The reductions and priority claims need independent review. The repository describes the extensive role of Astra in the research and writing.
