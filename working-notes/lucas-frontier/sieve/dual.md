# From two directions to one when 3 is forced

**Update.** The [squarefree proof draft](squarefree-complete.md) bypasses the abstract system below by retaining the arithmetic sign. The unrestricted linear question remains separate.

**The arithmetic has simplified the target.** In the [mixed squarefree problem](sqfree.md), a missing witness would force $3\mid h$ by the [two-quotient argument](triple.md). For composite $h$ other than 15 we can therefore retain a pair $3s$ with $s\ge7$ prime. This reduction has no size limit. It remains to exclude ordinary targets and both exceptional signs at these products.

![At 3s fixing one residue leaves two choices. An odd selection chooses exactly one.](dual.svg)

## The conjecture and its exact special case

Use the [original floor equations](pair_span.md#1-the-common-system) at $p,s,ps$ with a fixed cutoff $a$, $p<s$ distinct odd primes. Write $B$ for the combined matrix, $T(c)$ for the ordinary target with inverse label $c=L^{-1}\bmod ps$. Fix $r=p$ or $s$, and put $F=\{c:c\equiv d\bmod r\}$ among unit labels for a nonzero $d\bmod r$.

A family survives when some binary weights give
$$
 BX=\sum_{c\in F}\lambda_c T(c),\qquad \sum_{c\in F}\lambda_c=1 .
$$
Blocking a family is equivalent to exhibiting a row combination $w$ with $wB=0$ and $wT(c)=1$ for every member. This is separation of $(0,1)$ from the span of the augmented columns $(B_j,0),(T(c),1)$. A direction is blocked if every family in it is blocked. The [two-direction conjecture](pair_zero.md) asks that **at least one direction be blocked** for each $ps\ge21$ and cutoff. Every individual solution survives in both directions. The reverse implication would have to account for the possibility of two different mixtures.

**At $p=3$ the distinction disappears.** Fix the residue modulo $s$. Only two labels are available by CRT, one for each nonzero residue modulo 3. The only binary combinations of odd weight are singletons. Thus survival at $s$ is equivalent to an ordinary solution. This also makes blocking either direction equivalent to excluding all ordinary solutions. The [Lean proof](PairThree.lean) applies to every prime $s>3$ and cutoff. Neither exceptional sign is included in this equivalence.

## What can now be eliminated

* [Exact elimination at $3s$](split3.md) reduces $2(s-1)$ position bits to $s-1$ marginal bits for every cutoff, ordinary label and exceptional sign. Two polynomial congruences share the orientation variable. A greatest common divisor determines every possible lift, even in singular cases. All 83,128 tested memberships and the kernel dimensions through $s=79$ agree with direct elimination.
* [One step from the middle](center3.md), four upper rows add to zero. This rules out both exceptional signs at that cutoff for every $s\ge7$ and restricts about one third of the ordinary labels. A separate calculation handles 5.
* [Third and quarter cutoffs](quarterrank.md) give exact nullities for the auxiliary folded operators at every odd modulus. Fourteen prime-level tests exclude all partners at specified cutoff residues. These are ranks for an intermediate operator. They do not by themselves determine the original system.
* [Actual arithmetic counts](realization.md) restore the sign and projection constraints. Even prescribing the cutoff, return and many local square conditions still allows every vector at one fixed divisor when the omitted factors and coefficients vary. The [analytic step](circle.md) needs independent review. Tests involving additional divisors or Lucas terms can still restrict those vectors.

The remaining question for this route is whether the polynomial conditions at $3s$ are inconsistent for every $s\ge7$ and every label and cutoff. A positive answer would suffice for the composite-cofactor step, subject to the arithmetic drafts. The general two-direction conjecture for $p>3$ remains a separate open question.

## Finite evidence

We extended the [two earlier computations](pair_zero.md) from product 1,200 to 2,000. One implementation eliminates rows carrying packed target bits, the other tests augmented column spans. We identify reflected cutoffs and simultaneous negation of ordinary labels.

| Quantity | Through 1,200 | Through 2,000 |
|---|---:|---:|
| Pairs including the control 15 | 234 | 396 |
| Pair and cutoff choices | 72,145 | 202,531 |
| Families fixing the larger prime | 5,075,626 | 22,677,806 |
| Such families surviving | 2 | 2 |
| Cutoffs surviving both directions | 1 | 1 |
| Pairs of product at least 21 admitting an individual solution or either sign | 0 of 233 | 0 of 395 |

The two survivors at the larger prime remain 15 and 77. At 77 the other direction rejects all families. At 15 a genuine ordinary solution exists. All 162 additional pairs reject every family at the larger prime and both exceptional signs. [New row output](cross-extension.txt). The range through 2,000 is computational evidence, with a separate [Lean finite check](pair-lean.md) through 300.

## What Lean checks

* [PairDual](PairDual.lean) checks the certificate alternative, its equivalence with the two-direction formulation and the implication for ordinary targets and recognition.
* [PairThree](PairThree.lean) checks the converse at 3.
* [PairMass](PairMass.lean) checks the actual prefix counts, projections, endpoint correction and free parity at a unit endpoint.
* [PairTriple](PairTriple.lean) checks the residue-field identities and the contradiction from the prime-divisor character tests and residue hypotheses. The upstream number theory is on paper.

[Declaration and axiom log](dual-lean.txt). Rebuild with the [Lean dependencies](../../lean/) prepared. Run the [previous checks](pair_zero.md#reproduce) for the initial range, then the following from this directory with GNU C++17 and Python 3.10+ with assertions enabled.

~~~sh
bash verify_dual.sh | diff - dual-lean.txt
bash verify_cross_extension.sh
python3 -B audit_triple.py
python3 -B audit_realization.py
python3 -B split3.py
python3 -B center3.py
python3 -B quarterrank.py
~~~

These drafts concern [Granville, §7](https://arxiv.org/abs/1212.6306). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in the mathematics, software, verification and exposition. No claim of priority is made.
