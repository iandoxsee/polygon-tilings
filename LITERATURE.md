# What appears to be new?

**Literature review, 27 December 2026.** The rankings below concern the value of further review. A candidate is a precise difference from the closest work found. This search cannot establish priority. Results described as reported include unrefereed projects. No external Lean development was rebuilt. The local tests check the statements specified in each note.

## Recommended order of review

| Priority | Question | What is worth checking first | Principal risk |
|---|---|---|---|
| 1 | [Mixed flips](flips/README.md) | Count the isolated states of the twelve-sided disk. Then inspect the connected five-triangle example. | Which moves and endpoint tiles the question allows |
| 2 | [Aztec pillows](pillows/README.md) | Check the [gcd theorem](pillows/gcd.md), especially descent at 2 and 3 and the two exceptional irrational matches. | Reliance on a recent external product formula |
| 3 | [Equilateral pieces](triangles/README.md) | Verify the coordinates, then the ten small exclusions and the recurrence bounds separately. | Completeness of the map reduction and analytic estimates |
| 4 | [Ribbons](ribbons/quadrant.md) | Check the unbounded-parameter reduction and the four positive cases. | Older informal polyomino literature, finite corner bound |
| 5 | [Darts](darts/growth.md) | Check cancellation in the growing numerator and the coverage proof. | Older constructions for quadrilaterals and the distinction between two cut schemes |

Further specialist review is worthwhile for the domino and fixed-seven Mondrian arguments. The scalene and hexagon folders are particularly useful for replication. Independent checks and classifications allowing repeated shapes retain value even when an existence question is settled.

## Square–triangle flips · catalogue 67–68

[Fernique and Sizova, §4 and Conjecture 1](https://arxiv.org/abs/2406.16402v1) explicitly allow rhombi in the two endpoint tilings. Their Figure 4 gives the local move. [Oxborrow and Henley](https://doi.org/10.1103/PhysRevB.48.6966) is the earlier zipper reference. [Imperor-Clerc et al.](https://arxiv.org/abs/2406.13509v1) discuss lifted geometry, compositions and charges. Those quantities alone give no path between two specified states.

* **Candidate counterexample and count.** A disk with exactly two isolated tilings. More generally the [layer construction](flips/layers.md) gives exactly binomial(p+q,p) tilings, all isolated. The case p=1 realizes every prescribed number ≥2.
* **Separate candidate.** In the [nonagon](flips/detours.md) there is a connecting path but every legal first move increases Euclidean distance for the moving triangle. The graph has 87 reachable states and shortest distance ten. At scale m the charge argument gives at least 8m³ flips versus the individual distance sum 6m³.
* **Boundary.** The pure square–triangle endpoint question survives these examples. A claim about arbitrary local moves would also be much stronger.

## Aztec pillows · 73

[Tong, pp. 2–3](https://arxiv.org/abs/1406.0669) records divisibility at weight one and observes the same pattern separately for the small and square parts. See also [Hanusa, §5](https://arxiv.org/abs/math/0512060), [Lai, Problem 29](https://arxiv.org/abs/2109.01466), and [A112833](https://oeis.org/A112833).

**Already reported.** David Ihle's [Mathebeweise](https://github.com/Xaragan/Mathebeweise/tree/2fe05b536b7b8ab257f3522e67293772ca7d3a35) gives the weighted product, Propp factorization, and numerical forward divisibility. We inspected the Lean statements and the symmetric-product identity. The polynomial forward direction and separate factor divisibilities follow directly by embedding rotation classes. The independent determinant is an implementation check.

**Candidate extension.** The [converse](pillows/README.md) recovers divisibility of shifted indices from divisibility of the full polynomials, with shifted order 4 exceptional. The fixed factor has no exceptions. For the paired factor the exact [exception table](pillows/factors.md) includes shifted order 7 dividing into orders divisible by 12 or 30. The proof uses the cyclotomic field of one triple and [Mann's short-relations theorem](https://doi.org/10.1112/s0025579300005210). The converse for counts at weight one is false.

**Stronger candidate.** The [gcd theorem](pillows/gcd.md) aims to describe every common factor, even when neither polynomial divides the other. The proposed distinction is the classification of equal triple values at incomparable primitive orders, including the pairs 15 and 20, and 16 and 24. The earlier pillow references above supply the problem and product input. Priority for the collision classification is unverified, particularly in work on short trigonometric relations and spectra outside the tiling literature.

## Equilateral pieces of different sizes · 13–16

[Richter, Theorems 1 and 2](https://arxiv.org/abs/1903.10431v1) supplies the target upper bounds, lower examples and missing entries. [Journal record](https://doi.org/10.1016/j.disc.2019.111745). [Drápal and Hämäläinen](https://arxiv.org/abs/0910.5199) enumerate triangle dissections. Their framework anticipates the use of Eulerian maps. Ordinary triangle counts alone do not control signed side repetitions after removing corners.

* **Direct candidates.** Hexagon of order 20 with 16 lengths and triangle of order 27 with 22, both avoiding translates. Richter left multiple possible values at these orders. These witnesses can be checked without the recurrence estimates.
* **Computer-assisted candidates.** [Ten exclusions](triangles/exclusions.md) address hexagons of orders 12, 13, 16, trapezoids 13, 15 and parallelograms 13, 14, 16, 17, 20. The method completes the board to a triangle, bounds six-way junctions, and examines signed sizes from rooted maps. The replay agreed on all twelve runs including positive controls at 14 and 17. A reviewer should check why every admissible tiling must appear.
* **Longer candidates.** Recurrences attaining the remaining large-order optima. For ordinary hexagons the proposed value is n−4 for n≥9. For t-perfect triangles it is n−5 at 15 and every n≥17. Check the effective bounds separately. The [plane problem of using every positive size](https://github.com/Sinity/tilings) has different quantifiers.

## Ribbons · 35

[Raychev, §§2–3](https://arxiv.org/abs/2609.13641v1) treats two crossing bars and provides the bent-strip implication. [Dahlke’s Gun theorem, §1](https://github.com/eklhad/trec/blob/master/theorems/gun) explicitly observes propagation along the floor for width-two tiles with opposite corners. This anticipates the rectangle obstruction when the rise is one. Compare [Golomb](https://doi.org/10.1016/0097-3165%2889%2990082-4) and [Reid](https://doi.org/10.1006/jcta.1997.2788), bibliographic leads requiring further full-text comparison.

**Candidate difference.** The [finite-row proof](ribbons/README.md) allows mixtures with arbitrary span under its convexity and extremal-row conditions. The strongest standalone target is the two-turn quadrant classification. For sorted arm lengths a≤b and rise c, the positive triples are (1,b,1), (1,2,2), (2,3,1), (2,3,2). Plane tileability is elementary. Half-plane and infinite strip cases beyond the proved implications are separate.

## Odd dart dissections · 26

[Deng and Praton, Theorems 2–6](https://arxiv.org/abs/2308.06423v1) already use the line through the reflex corner, obtain all odd counts from the numerator upward and give smaller examples and transfers to kites. Their references include [Jepsen, Sedberry and Hoyer](https://doi.org/10.2140/involve.2009.2.89). [Krachun's Stein result](https://arxiv.org/abs/2611.20240) concerns balanced polygons. The two pairs of sides of the dart here do not balance by parallel direction.

**Candidate difference.** Vary the line to obtain the sharp reduced numerator N²−8 for odd N≥5 in that scheme. Then use nested affine dissections to give log numerator at least (1/16−o(1))N log N for all sufficiently large odd N. This second claim is a lower bound from constructions. Neither establishes the minimum odd count for every dart.

## Domino denominators · 74

**Updated assessment.** See the [focused comparison](dominoes/priority.md). Width 13 is explicit in Guo and Tao’s Remark 5. Their Conjecture 9 already predicts the primitive identities behind all four fractions. Two earlier GitHub drafts claim overlapping prime-power results and stabilization for each fixed finite prime set. The proposed difference is a single uniform bound and a proof of their classification for [specific infinite families](dominoes/four-primes.md). Treat the older novelty estimates below in light of this overlap.

[Stanley’s fixed-width paper](https://doi.org/10.1016/0166-218X%2885%2990042-3) is the original source. [Guo and Tao, Lemma 3, Theorems 4 and 6, Conjecture 10](https://arxiv.org/abs/2605.28195v1) supply the collision criterion, both repeated-root families and the odd prime result attributed to Lagarias. They explicitly discuss the Sylvester–Pell connection and numerical work through width 50. The test for square primitive parts through 10,000 they cite is a different computation.

**New proposed extension.** [The prime support test](dominoes/support.md) uses valuation parities in the smaller real fields and a modular test covering arbitrary exponents. This gives the full criterion for rad(n) ≤ 100,000 or prime divisors at most 29. It does not decide Robinson’s unrestricted square question.

**Earlier candidate difference.** Simplicity for prime powers and for 2ᵃ3ᵇ and 2ᵃ5ᵇ in the parameter n=width+1, with the higher odd prime powers of particular interest. The [separate finite check](dominoes/finite.md) covers every width through 2,999. A related [square-class paper](https://doi.org/10.1142/S1793042115500414) assumes odd parameters in its abstract. The Pell parameter is even. See also [square classes with odd parameters](https://doi.org/10.1006/jnth.1998.2280). The possibility that a more general number-theoretic theorem already supplies the needed nonsquare lemma deserves expert checking. No general proof of Conjecture 10 is claimed.

## Exactly seven Mondrian rectangles · 22–25

[Dalfó et al.](https://arxiv.org/abs/2007.09643) supply the limiting pattern. [O’Kuhn and Slaughter, §2 and Conjectures 1–2](https://arxiv.org/abs/2610.19193) give the 280 family and motivated the problem. The [proposed new step](mondrian/README.md) is a lower bound over all layouts **with exactly seven pieces**, giving liminf 280 on squares and 8 on nonsquare rectangles as both dimensions grow. The construction reaching 280 has prior provenance.

**Retire the unrestricted existence targets.** [Ho Kim](https://github.com/skyho0526/perfect-mondrian-partition) gives a perfect 42-piece square. [Platers and contributors](https://github.com/platers/mondrian-problem) and [Slaughter](https://github.com/FreemanSlaughter/perfect-mondrian) give smaller piece counts and a perfect nonsquare rectangle respectively. Integral dilations give unrestricted liminf zero for both shapes. This resolves the literal unrestricted version of Conjecture 2. [Unbounded limsup](https://github.com/skyho0526/mondrian-defect-unbounded) is compatible with that. Improving the all-side [Garrison, Seiler and Semchankau bound](https://arxiv.org/abs/2609.01998) remains a different direction. The minimum-piece computations need separate review.

## Congruent scalene triangles · 01–04

[Beeson v4, Tables 1–2](https://arxiv.org/abs/1812.07014v4) and the cited Laczkovich and Harries reductions give the candidate families. [Bonfioli’s census](https://github.com/ElVec1o/erdos634_primes_and_N200) reports decisions through 400 allowing both shapes to vary. Its exclusion of a count rules out every target. Its positive cases can use a different target. See also [earlier project, results 10, 27 and 45](https://github.com/ElVec1o/erdos_634_proof) and [Zenodo](https://doi.org/10.5281/zenodo.23400433).

| Counts | Assessment for the equilateral target |
|---|---|
| 15, 24 | Beeson eliminates the relevant non-right rows. Keep as controls. |
| 56, 60, 105, 120 | Already absent from the general census. Both specific 105 rows are also covered by earlier work. Keep as independent replays. |
| 40, 80, 96 | The general census contains all three counts. The possible additions here are the fixed-target exclusions of the three specific non-right tiles, particularly the [elementary proof for 40](forty/README.md). At 96 there is a right-tile construction. We did not establish priority over all the project archives. |
| 135, 160 | The external 135 exclusion gives an immediate extension through 159 by candidate enumeration. At 160 a positive general count leaves the specific equilateral candidate undecided here. |

[Zhang v4](https://arxiv.org/abs/2512.22696v4) gives the trapezoid construction. [Harries, construction thresholds](https://github.com/jphme/math-problems/blob/54ff4bcaf9bffedf80a4fecab7cc6cabb904a294/progress634/progress634.tex#L1027) already gives the sharpened 120° formula and the very same (32,45,67) example at m=9. Credit the method to him. The [60° adaptation](scalene/threshold.md) and infinite family are a small extension. Bonfioli also reports a (3,5,7) tiling at side 60, crediting earlier work by D. Paliy. Avoid inferring impossibility from the informal threshold discussion in Zhang.

## Lattice hexagons · 17–21 and the three-piece formula

Use [Roldán's preprint](https://arxiv.org/abs/2612.12915v1) together with [the author's dated update table](https://github.com/ErikaRoldanRoa/sophie-taeuber-arp-problem/tree/601324d454173ce5c0462810a28e3c0ddce0867c).

* **Prior results.** [Ho Kim](https://github.com/skyho0526/hexagon-three-polyiamonds) and others give the three-piece formula. [Destopirow](https://github.com/Destopirow/sophie-taeuber-arp-four-pieces) reports no defect one and precisely the positive Pell family for defect two, plus the same quantitative lower bound obtained in our exploration. These are replication topics.
* **Prior construction.** [Study 01 and Study 02](https://github.com/cazzokenny/Sophie-Taeuber-Arp-Problem/tree/952d5c197c56f110d399c18fba54216a2f2ef821) report minimum count nine and minimum side 504 for nine pieces. Their index distinguishes partial formal coverage of minima from verified witnesses. We checked all twelve witnesses directly. Neither minimum follows from that check. [Randal Pope](https://github.com/ecological/taeuber-arp-hexagons) reports exclusions through side 49 across counts, a uniform 6000 n^(2/3) bound and perfect partitions for all counts ≥73.
* **Remaining candidate.** Classify *all* equal-area layouts allowing repeated shapes for counts five and six, including first integral scales and maximum distinct shapes. The earlier perfect-partition exclusions overlap the corollary. We found no corresponding tables of all five and eighteen layouts in the two manuscripts compared. Comparing all auxiliary archives and subsequent revisions remains worthwhile.

## Local plane geometry · 47–48, 55

[Džuklevski, discussion of Mann’s conjecture](https://arxiv.org/abs/2612.06357v1) concerns two layers of convex polygons with at least seven sides. Our [first-layer obstruction](plane/corona.md) adds whole-edge matching and at most one repeated pair of lengths. It does not address arbitrary edge subdivisions.

[Smith, Myers, Kaplan and Goodman-Strauss, Lemma 2.1 and concluding questions](https://arxiv.org/abs/2305.17743v2) already provide the alternating red and blue construction and smooth case. Our [sufficient condition](plane/spectre.md) uses the first bend at a red endpoint to handle polygonal paths with turns below 60°, excluding 30° turns and a first turn of 45°. This is a partial extension. It leaves open whether any path permits additional tilings.

## Other pilot topics taken off the shortlist

* **Rectangular order five (32).** [Polyomino Odd Order](https://github.com/mathdiscoveries/polyomino-odd-order) reports a Lean exclusion for every nonrectangular polyomino, resolving the grid target if verified. No reason to lead with a small search.
* **Benzels (70–72).** [Propp’s updated status](https://arxiv.org/abs/2206.06472) and [generalized compression](https://arxiv.org/abs/2403.07663) provide the baseline. For Problem 7, the [workbench](https://github.com/KokunoYumeto/benzel-workbench) describes the residue-zero construction and credits [Sharma’s earlier submission](https://mathdb.com/p/405267/existence-of-benzel-tilings-with-nonnegative-conway-lagarias). The claimed coverage supersedes our small existence tests. Counting straight bones and proving increasing 2-adic divisibility for stones are distinct questions.
* **Heesch numbers and undecidability.** Results in [hyperbolic geometry](https://arxiv.org/abs/2603.27827) and [three dimensions](https://arxiv.org/abs/2610.24281) leave the planar convex question separate. The [disconnected polyomino theorem](https://arxiv.org/abs/2612.35666) changes the landscape for decision questions. Connectedness is essential to the residual targets.

## Search limits

The [query ledger](searches.tsv) records 141 successful query responses across arXiv, Crossref, MathOverflow and public GitHub repositories. Counts include duplicates, irrelevant results and zero-hit queries. The arXiv screens used the first 50 results per query, Crossref 12 or 18, MathOverflow 35 and GitHub 20. Additional work included following paper references, checking source files, comparing versioned repository notes, checking an OpenCitations response for Richter and checking OEIS. Full-text comparisons focused on the papers and project sections cited above. A search hit alone is bibliographic evidence only.

Coverage is weakest for unpublished archives, non-English sources, paywalled literature, and projects not indexed by title or README. OpenAlex quota limits and unavailable Semantic Scholar results prevented a systematic forward-citation census. No comprehensive MathSciNet or zbMATH check was made. Corrections and earlier sources are welcome.

## Six and seven prescribed square sizes

[Wang and Sun, conclusion](https://arxiv.org/abs/2612.08705v1) classify five sizes and discuss continuous sliding as a direction for further research. The [31 proposed classes](explorations/squares.md) concern the fixed ratio 1 to 2 to 3 to 4 to 5 to 6. General six-size ratios remain outside this calculation. Priority for the particular ratio is unverified.

The [seven-size extension](explorations/squares.md#adding-side-length-7) fixes sizes 1 through 7. The [proposed half-grid criterion](explorations/sliding.md) instead addresses the structural question from the conclusion of Wang and Sun for all commensurable sets. The four-size illustration is a known sliding case. The potential contribution is the argument via the action on fault heights. A wider check of rigidity results on periodic tilings is still needed.

## Edge-to-edge heptagon coronas

[Džuklevski](https://arxiv.org/abs/2612.06357v1) discusses Mann’s broader conjecture. The [pattern exclusions and angle bounds](explorations/heptagon.md) concern a complete first ring with full contacts at the central vertices. The proposed refinement for four lengths is a strict upper bound of 60° on the smallest angle, with stronger bounds for individual patterns. The unrestricted case, including partial contacts, remains outside this result. Priority for these restrictions has not been established.

The [two-ring argument](explorations/second.md) addresses the restricted form of Mann’s conjecture for strictly convex heptagons with at least four distinct lengths and edge-to-edge contacts. It combines reciprocal neighbor choices, walks through indexed corners and vector closure. The evidence for novelty is provisional. The cited survey of the problem does not establish priority for this restriction.

## Two unbounded prime factors

[Guo and Tao](https://arxiv.org/abs/2605.28195v1) pose the unrestricted denominator problem. The [prime pair bounds](dominoes/density.md) combine the earlier square-class reduction with counts of congruence classes. The prime number theorem for arithmetic progressions and the Chinese remainder theorem are standard inputs. No optimality or priority is claimed.

The [density-one draft](dominoes/one.md) treats fixed numbers of prime factors. Its main additional step is cancellation across the exponent vectors in a Sylvester–Pell factor, using a large prime divisor of the period and repeated Cauchy–Schwarz. It draws on classical distribution and character-sum theorems. A literature comparison with general results on squares in Lucas sequences and their cyclotomic factors is still needed. This draft has no independent review.

## Number of sliding parameters

[Wang and Sun](https://arxiv.org/abs/2612.08705v1) motivate a structural study of sliding. The [parameter bounds](explorations/dimensions.md) use an electrical network on levels, an adaptation of the classical squared-rectangle method of Brooks, Smith, Stone and Tutte. Individual perfect dissections, including the Moroń example, are prior material. The candidate contribution is the relation between the number of independently movable strips and disjoint sets of normalized sizes. Previous work on cylinder dissections deserves a separate priority check.

## Size sets drawn from 1 through 8

The [37-set classification](explorations/survey.md) applies to a finite selection of six-, seven- and eight-size ratios. It includes the two earlier consecutive lists. A classification with variable lengths comparable in scope to [Wang and Sun’s five-size study](https://arxiv.org/abs/2612.08705v1) remains a distinct problem. No priority claim is made for these particular counts.

The [nine-size count](explorations/nine.md) extends this fixed-ratio survey. The [strip catalog](explorations/cylinders.md) addresses all integer subsets through side 11. The [side-18 threshold](explorations/offsets.md) asks a different optimization question from minimizing the number of sizes. The upper bound uses a known rectangle. The proposed lower bound also covers cylinders with no vertical cut. Priority for these classifications and bounds remains unchecked.

## Heptagons with three lengths

The [11 pattern exclusions](explorations/three.md) extend the four-length test under the same local assumptions. Keeping angle costs in the directed walk leaves only two words in the 3+2+2 case. This is a restricted step towards Mann’s conjecture. Its priority is unverified.

## Equality in the 160-tile contact bound

The [patch argument](explorations/patches.md) combines equality in the signed block counts with propagation across 7-edge rows. It uses the direction framework credited in [the original contact note](explorations/contacts.md). Priority for the patch count is unchecked. This is a conditional restriction, and leaves existence at 160 open.

## Further results awaiting independent review

* The [prime-pair refinement](dominoes/combined.md) uses the same reduction as the earlier estimate. The additional work is a finite sieve retaining the common base residues and their possible Pell witnesses. The limiting upper bound remains positive.
* The [15° restriction](explorations/acute.md) combines exact vertex sums and projection in the 3+2+2 case of the two-ring problem. It assumes full contacts.
* The [four sets with two offsets](explorations/companions.md) use the previous catalog and exclude additional strip orbits sharing a period.
* The [59-split analysis](explorations/fifty-nine.md) builds on the signed block method and the preceding 58-split argument. Existence remains open here.

No further priority search has been completed for these refinements.

## Unbounded exponents on almost every prime tuple

The [mixed-order cutoff and its density consequence](dominoes/all-powers.md) extend the prime-power trace approximation to squarefree radicals with at least two odd primes and no factor of two. The proposed contribution is the explicit cutoff in terms of the totient and its use in removing the exponent restriction. This deserves comparison with prior work on perfect powers in cyclotomic factors of Lucas sequences. No priority or independent verification is claimed.

## Minimal domino recurrences

The [product expansion](dominoes/stanley.md) uses the Kasteleyn and Temperley–Fisher formula with Stanley’s fixed-width interpretation. The two sources of repeated roots come from Guo and Tao. We make no priority claim for the positive-coefficient argument or for counting the resulting collisions. The [order calculation](dominoes/orders.md) proposes a sufficient norm hypothesis and a finite verification through width 999,999. The [prime-tuple corollary](dominoes/stanley.md#a-stronger-consequence-for-almost-every-prime-tuple) concerns irreducibility for most tuples, conditional on the arguments of the linked drafts. The [additional references](dominoes/priority.md) narrow the candidate contribution. A full priority search remains incomplete.

## Projection and strip extensions

The [three-length projection argument](explorations/balanced.md) addresses the two remaining 3+2+2 words in the edge-to-edge restriction of Mann’s problem. The [strip thresholds](explorations/offsets-128.md) combine the earlier symmetry argument with a finite enumeration and a bound on disjoint normalized size sets. Both are proposals awaiting independent mathematical and literature checks.

## Split contacts through 61

The [exceptional line test](explorations/seams.md) uses the direction and parity method credited in the earlier work and the blocked-segment method of the triangle search. The proposed extension limits where the contact rules can fail, allowing a finite search for a lower bound. This addresses a necessary condition for a particular board and tile, leaving the existence question open. Independent replication and comparison with other searches are needed.

## A finite reduction for domino repetitions

[Inheritance of repetitions](dominoes/inheritance.md) follows directly from the product representation. The [finite reduction](dominoes/lift.md) uses mean squares of cyclotomic integers and a map preserving equalities of two-term sums. The application to bounded denominators and the [two- and three-prime result](dominoes/three-primes.md) are candidates for specialist review. Comparison with earlier results on small cyclotomic integers, sparse polynomial squares and additive relations among roots of unity remains necessary. The [internal review](dominoes/audit.md) records verification scope. No priority claim is made.
