# Manuscript outline · The minimum recurrence order for rectangular domino tilings

**Update.** The [first manuscript draft](manuscript.md) also treats integer exponents, pointwise powers and odd cylinders. This page records the earlier outline.

**Working title and structure for a research paper.** The main result is a proposed computer-assisted proof. The [proof guide](all-widths.md) links the current arguments and programs. Before circulation, consolidate them into a single document and have independent readers check the reductions and the software.

### Abstract draft

Fix a positive integer k and count domino tilings of k by l rectangles as l varies. Stanley’s explicit denominator has degree 2^ceil(k/2). Guo and Tao exhibited two families of repeated roots and conjectured a classification of the underlying subset identities. We propose a proof of that classification by bounding the possible reduced denominators in a relation among the positive factors of the rectangle formula. A cyclotomic coefficient argument gives one finite modulus, independent of the width. Quadratic characters of Pell numbers then certify the remaining nonexceptional orders. Counting the images of two small sets of binary choices gives the minimum recurrence order and the complete root multiplicity distribution. The ratio of the order to Stanley’s degree depends only on k+1 modulo 210.

### 1. Introduction and results

* Give the width-13 example with 128 terms and 112 distinct bases. Keep even-length indexing separate.
* State the primitive-subset theorem first, then the repeated-root criterion, minimum order, multiplicities and density. Distinguish simplicity from irreducibility.
* Credit [Stanley, Guo and Tao and related drafts](priority.md). Verify the precise statements and bibliography against the original publications and check subsequent versions before claiming novelty.

### 2. Positive factors and square classes

Derive the positive-weight expansion from the rectangle product. Explain sign parity. Isolate each square class by averaging logarithms after squaring, then replace the ambient parameter by the least common multiple of the denominators used. State the abelian-field obstruction as a separate lemma.

### 3. Uniform denominator bound

Prove the integral expansion, congruence modulo two, variance identity and trace estimates. Treat the 2-part separately. Develop the Laurent polynomial obstruction, determinant and path bounds, including nonunit directions. Present the earlier cutoffs only as intermediate lemmas needed for the final modulus.

### 4. Finite coefficient searches

Describe scaling and sign symmetries, the reduction to two active indices, the common discrepancy at first powers and the modulo-eight test. Give the separate-coefficient search and prove each rejection rule. State explicitly which arguments require the center to be empty. Tabulate all finite ranges and search counts.

### 5. From norms to subset identities

Derive the norm formula and local obstruction at primes dividing the denominator. Prove separation within and between good orders. Explain the two possible character tests and the enumeration of all 247,726,080 divisors, including the four omissions. Treat the small and exceptional orders, prove the identities, and include the rational interval certificate for the last exponent vectors.

### 6. Counting and consequences

Display the primitive vectors after substitution. Count the two maps on 8 and 32 inputs, tracking signs and multiplicities. State the 210-periodic distribution, density 9/10 of simple widths, and examples at 13, 29 and 209. Explain why the proof does not decide general Pell square questions or polynomial irreducibility.

### Reproducibility appendix

Give executable pseudocode alongside the [replay list](all-widths.md#reproduce-the-computation). Include program versions, exact arithmetic bounds, independent implementation differences, totals before and after exclusions, and a frozen source revision. Emphasize what is shared between verifiers. Obtain an external check of the completeness of the slot searches and the local-to-global norm argument.

### Disclosures

Describe the extensive role of Astra in mathematical exploration, proposed proofs, software and drafting. Separate internal computational agreement from independent mathematical review. Record corrections and related work discovered during review. Decide authorship and submission venue with the human author before circulation.
