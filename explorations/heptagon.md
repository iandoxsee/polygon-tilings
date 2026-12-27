# A restriction on the first corona of a convex heptagon

**Proposed computer-assisted result.** A convex heptagon with all interior angles strictly below π and a complete edge-to-edge first corona of congruent copies has at most **four distinct side lengths**. Reflections are allowed. It suffices that at each vertex of the central copy the incident tiles fill a whole neighborhood and their edges along each ray match in full. In particular, the same restriction applies to a second corona with these hypotheses.

[Mann's conjecture, discussed by Džuklevski](https://arxiv.org/abs/2612.06357v1), concerns all convex tiles with seven or more sides. Even proving the analogous statement for all edge-to-edge heptagons would require dealing with further patterns. No conclusion here covers partial contacts.

## The finite test

Suppose there are at least five distinct lengths. Merge length classes arbitrarily until there are five. Every actual matching still has equal labels. The cyclic word of seven labels now has either one triple or two pairs, giving 16 words up to rotations, reversal and relabeling. The labels can be normalized by the index of their first occurrence.

Number the vertices modulo seven and write wᵢ for the label on the side from i to i+1. Across each central side choose an ordered pair of consecutive vertex indices of the neighboring copy, in either direction, with the same edge label. This fixes both of its angles at the central side's endpoints and both of the free ray labels there. Two consecutive choices a and b at vertex i force the three indexed corners i, a[1], b[0] in this star. Convexity and the full-edge condition keep the two neighbors distinct.

To fill any gap between the neighbors, use the multigraph on labels with one undirected link for each corner j, joining wⱼ₋₁ to wⱼ. The gap tiles give a walk connecting the two free labels. Delete closed subwalks, obtaining a simple path, possibly empty. The retained angles together with the three forced angles sum to **at most** 2π. This relaxation permits extra configurations and loses no actual corona. Reject a row of indices with four or more distinct entries. Any four distinct indexed angles sum to more than 2π because the other three sum to less than 3π.

## Integer certificates

Put dᵢ = 1 − Aᵢ/π for interior angle Aᵢ. Each dᵢ lies strictly between zero and one and their sum is two. A retained row r of indices implies

    sum over entries i in r of dᵢ ≥ length(r) − 2.

Repetitions count. In each line of weights.txt the comma-separated positive integers multiply the following rows in order. For example, 0255 as a row counts index 5 twice. Add the weighted rows to get c·d ≥ b. The sum of the two largest coefficients bounds c·d from above. The bound is strict unless all coefficients agree, since moving mass from any smaller coefficient to a larger one is possible at an interior point of the box. Each certificate has b above the bound, or equal with nonconstant c.

Run `python3 heptagon.py`. The verifier checks the 3,513 certificates using integers, then branches over the neighboring edges and all possible reduced paths, including the closing star. It discards a partial assignment as soon as its rows include a certified contradiction. The 16 output rows each have zero survivors. No linear solver is used for verification. The optional `--regenerate` flag uses SciPy to find weights afresh and overwrites the certificate file. Discovery uses floating point but each resulting contradiction is checked exactly.
