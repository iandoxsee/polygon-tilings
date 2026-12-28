# Independent review of the two square-parameter Lucas drafts

*AI-assisted adversarial review of a working draft. Line numbers and file names refer to the draft before corrections. This is not external peer review.*

**Verdict.** I found no mathematical obstruction to either claimed theorem under its stated hypotheses. I would retain both results as written proofs subject to review and make the clarifications below. The extension of the path argument to prime levels works. Its essential hypotheses are the vanishing of all primitive pair bits, the odd level greater than one, and divisibility of the Jordan totient by 16. Neither proof has been checked end to end in Lean in this review.

I used the copies in `polygon-github-early/working-notes`. The SHA-256 prefixes of `lucas-frontier/even/all-odd.md`, `even/split.md`, `four/split.md` and `fibonacci/unrestricted.md` are respectively `41e8ebe8eef5`, `75f4a337ec66`, `8189f33f4966`, `ae3bca7ab2dc`. Below, “base” refers to the last file. I read the local Lean statements and relevant definitions. I did not rebuild the Lean project.

## Odd indices with 4 dividing P

### Splitting and signs

The factorization in `even/split.md` §1 transfers to the plus sign by replacing H by −H **only within that factorization and order argument**. Keep H congruent to 1 modulo 4 in the comparison. At a prime dividing the plus norm use the trace −P/H and roots −Hz and −H/z. Their ratio has the same order as z because the order is odd. When the rational prime is prime to m, the rank is m, the roots are distinct, and the opposite trace would require order 2m. This excludes overlap both with the other sign and with earlier factors. Thus the odd exponents remaining in this norm under failure can occur only at the largest prime q of m. The order argument also gives the claimed divisibility of d.

At `all-odd.md` lines 23–29 I recommend adding these details.

* Pick an integer t with Ht ≡ −P modulo the plus norm. It exists by coprimality. The congruences and size hypotheses in `QuarterLaw.upper_law` (lines 141–146) then match exactly. For positive odd u the unit is the symmetric sum of the powers of ζ^x from −(u−1)/2 through (u−1)/2. This equals `TraceUnits.E` upon trace evaluation. Even for nonunit x a geometric sum using an inverse of u modulo m gives its inverse. Hence the symbol at any prime of the denominator is nonzero. If d divides x, evaluate the **sum** at the reduced root, since the fraction itself becomes 0/0.
* In the extra-prime case state explicitly that both whole Jacobi symbols, before and after multiplying x by s = q^v with v the exponent of q in m, equal their respective symbols at q. All other valuations are even. Frobenius equates the two q-symbols. The cancellation at sx therefore trivializes the symbol at x.

The last qualification matters. With P = 8, H = 1, m = 21 the plus norm is 267841 = 7 · 83 · 461. Take u = 5. For x = 1 and x = 7 the residue is −1 modulo 7 both times, a nonsquare. The two whole floor differences are 3 and 24. Thus cancellation at the second argument alone cannot trivialize the first local symbol. This example violates the hypothetical square class, exactly as required.

The interval cancellation also checks out for s ≡ −1 modulo 4. Reflecting gives (d/2, hd + d/4) for s = 4h−1. Remove h−1 full periods. The residual interval is the complement of (d/4,d/2) in one period up to nonunit endpoints. A full period vanishes in pairs. The conditional sum depends on j modulo d because u−1 is even. Removing q-multiples changes x to qx and the two sums agree by the ±1 congruence. In descending to the radical the correct indicator is d | (m/k)y if and only if k/q | y. At level 9 the only representative is 4, and u = −1 and 5 have the same nonsquare bit modulo 3 but opposite floor parities.

### Pairs and the signed identity

The identity A(t)−A(2t) = −z/v for t with denominator dividing odd v and centered numerator z also holds at integers. Pairing opposite residues gives the factor of 1 in the centered expression for B. Inclusion-exclusion supplies k/v since z scales by that factor. In the comparison at x and xu the linear difference is x(u−1) times the sum of the indices, which is even. At a composite squarefree level the affine parity count and correction (2) of base §4 apply unchanged, including when x is a nonunit. At a prime, B = I and twice I has constant parity on unit pairs. Thus the doubled difference at second coordinate 1 vanishes modulo two in either case. Scaling by the inverse of 2 at an odd lift of 2x preserves the indicator.

I checked the factor move in base (4) independently. At k = pL the sum over p lifts of A(c i/k) is A(c i/L) because p does not divide c. Deleting the lift divisible by p gives the second term of the stated difference. Swapping transfers p to the first entry and reverses that difference, also when doubling the second entry. The correction depends only on which prime factors divide the product. Iteration ends with a unit in the second slot. In §3 at (y+1,y) the first two terms are the values at w and 2w with w = y/(y+1) modulo k and second entry 1. The fourth is the value at 2(y+1), a unit. This proves the assertion even at the smallest composite case q = 5, d = 3, where the admissible residues 1, 2, 3 include both character values. After excluding the extra prime, symmetry follows by the factor move and unit transitivity, and subtraction by the shear preserves the three-way gcd until an axis.

At a prime the exact signed identity is valid. For nonzero c,e,c−e the cotangents a,b and b−a never vanish over nonzero frequencies. Substituting the doubled cotangents gives precisely 2(ab−st), and doubling permutes the frequencies. In the resulting congruence with e = 1 the character contribution is

    χ(c) + χ(1/c) + χ(c−1) − χ((c−1)/c) = χ(c) modulo two.

The constant contribution is **2J**. For a useful regression test, at q = 5, c = 2, e = 1 the four unsigned entries are −1/2, 1/2, 1/2, 1/2. Reversing the last sign gives zero. Keeping all plus signs would give one. In particular the integral-bit identity cannot be substituted prematurely. The two characters occur off 0,1. The ensuing 2-adic test leaves ±1 modulo 8. At 7,9 modulo 16 there are 4a+2 consecutive upper-quarter indices, whose sum is odd by pairing. At ±1 modulo 16, q²−1 is divisible by 32 and J is even at two. The axes vanish.

### Prime-level path and final contradiction

I rederived the required parts of base §§6–7 without the auxiliary factor of 3.

1. The determinant-one path exists by decreasing the denominator. Inserting mediants at adjacent odd numerators makes the parities alternate. Halving doubles exactly one denominator per edge and preserves the determinant. Each change of T is exactly 2I with the affected entry second. Consecutive denominators are coprime, including at the initial edge. Hence each change belongs to 4 times the rationals of odd denominator. Rebuild the alternating path for 2C when applying the result again. The first halved path need not itself alternate.
2. The unweighted cone calculation (10) uses v | C and primitivity of neighboring columns. Half-open coordinates give a product correction (v−1)/4 on each edge and once on the entire cone. Terms with just one integral coordinate cancel by reflection, while the double integral coordinate contributes −1/4 before subtraction. The adjacent Bernoulli coefficients combine by the column relation. At prime k = q the weighted interior correction at vertex i is exactly b_i times (gcd(c_i,q)²−q²), either 0 or −b_i(q²−1). The length cancels and 16 divides every remaining correction. Thus (9) implies (11). The integrality argument via 12t s(a,t) works for prime k too.
3. In (12) the reciprocal terms cancel because the weighted sum of v² is J₂. The linear term from the divisor sum vanishes since the sum of the Möbius weights is zero. No lower level is required. At k = q the final two correlation terms inside the weighted sum are q B_n(2C/q) − B_n(2C). Division by eight is legitimate and the first term on the right of (12) vanishes modulo two since 16 divides J₂. Taking C = ku gives the operator 1 + T_q in the prime case.
4. At n = p^e, peeling off the nonunits uses the previous exponent, with B₁ = 0. Fiber summation commutes with translations and gives the autocorrelation without dividing by the possibly even kernel size. The quotient has odd order p^(e−1). Inversion is a power of Frobenius there, since a power of 2 congruent to −1 modulo p lifts by successively raising to p. Squaring permutes the basis, so the group algebra has no nonzero nilpotents. This yields the projected linear relation. The lift to nonunits uses the bijection of the kernels under reduction and the paired terms for d and 2d.
5. The operator support is the set of positive divisors of squarefree k. They are distinct odd integers prime to p, even if some translations coincide at low powers. After adding the doubled terms the support is still distinct as integers. Raising coincidences up to sign to the power p−1 separates them modulo every sufficiently large reduced modulus. The pigeonhole multiplier may have p factors. Dividing out its gcd leaves positive distinct absolute shifts summing to less than the reduced modulus. At zero no nonempty subset contributes, and at the negative minimum exactly the unique singleton contributes. This proves the contradiction. In referencing `UnitPeel.Law` explicitly mention e = 0, which is automatic from B₁ = 0. The hypotheses of `ParityObstruction.obstruction` otherwise agree exactly.

As a check at the first surviving prime, take k = 17, n = 3, C = 17. Direct sums give Y−Y′ = 30 and P = −1224, both contradicting the corresponding forced divisibilities.

## Four times an odd square

The doubled-conductor proof also survives scrutiny.

* Pairing inverse roots gives s/z = β and the claimed factorization. Reduction is legitimate since s is invertible at all primes in the norm. For odd n the two distinct orders n and 2n cannot both occur among roots of the same reduced quadratic. The chosen factor therefore contributes the entire valuation at any prime outside M. An odd old prime has the stated cofactor bound. For M a power of 2 there is no odd old prime.
* The ring-of-integers calculation follows from reducing every power of ζ to a linear expression over the real trace ring and comparing with its conjugate. A prime above an odd rational divisor that contains B has trace P/s and residue degree one. The valuation formula for the norm thus has no missing degree or ramification factor. This also handles primes shared by the two norms, even if their corresponding ideals differ. At two the polynomial T²−T−x is separable modulo the maximal ideal. This proves the split or unramified assertion. At infinity the sign is exactly the indicated norm of the unit if δ = −1.
* At each halving of a conductor divisible by 4 and greater than 4, the smaller index of a pair ranges bijectively over positive representatives at the smaller conductor. The pair product has the sign of the doubled sine for k ≡ 1 modulo 4. At 2d the substitution j = d−2r gives the indicated cosine product and the sum of h is even by permutation. The conductor 4 base case requires k ≡ 1 modulo 8, as imposed.
* Granville's [arXiv:1212.6306v1](https://arxiv.org/abs/1212.6306) was checked against the local text at `audit-edition/referee/lit/1212.6306.txt`, lines 535–589, 593–627 and 638–709. Formula (5) applies to b = 3, c = −2, discriminant 1, with (−2/3) = 1. Its cyclotomic denominator is Φ_M(2). Proposition 4.1 excludes only 1,2,6. Proposition 5.3 gives the requested parity directly for exponent at least two, with the separate pair for cofactor 2 and prime 3. At exponent one the auxiliary count uses rational endpoints. I recommend spelling out the interval as [2u rad(e)/(eq), 2u′ rad(e)/(eq)) after removing multiples of q. This uses only the counting argument of Lemma 5.2. Its additional assumption about the reference sequence need not hold here.
* Clarify the scope of the endpoint assertion in line 60 by starting the sentence with “For 4 dividing M”. At squarefree even M the endpoint is integral and even. In the relevant case 4 | M, write h = M/R. Then h is even and 2u/h is integral precisely for h = 2 since u is a unit. Reflection toggles the parity exactly then. Simultaneous negation preserves the required equality modulo e, and the square case h = 2 is handled by the explicit pair. With 4 not dividing M, lcm(4,e) = 2e in the extra-prime case. With 4 dividing M, adding M to a lift switches its class modulo 2e and preserves the class modulo 4. The final residue comparison works even at e = 2 since ζ reduces to −1 and q is odd.

### Independent check of the extra-prime counting step

Here is a direct verification for the even cofactors used in the draft. Put r = rad(e), f = max(1,a−1), Q = q^f. For a = 1 first remove multiples of q as above. For a ≥ 2 use the original count. In either case taking u′ = u+e leads to the interval

    [2ru/(Qe), 2r(u+e)/(Qe)).

The admissibility condition on counted integers is coprimality with e when a = 1 and with eq otherwise. If r > Q then f = 1 and e = r = q+1 is squarefree with q ≥ 5. Take u = 1. The only odd integer counted is 1. Otherwise r < Q and the interval has length less than two. Choose a sufficiently large odd ℓ ≡ 1 modulo eq. Seek u in (ℓQe/(2r)−e, ℓQe/(2r)] so the interval contains ℓ and no other odd integer. There are φ(e) choices coprime to e and at most three are forbidden by q across the two consecutive blocks, since e ≤ q+1. This suffices for φ(e) ≥ 4. For e = 4,6 and q > e, at most one candidate is forbidden because odd multiples of q are 2q apart. The remaining explicit choices are

* For e = 2 and q ≥ 5 take u = (Q−j)/2, choosing j = 1 or 3 to make u odd.
* For e = 4 and q = 3 take u = Q−2.
* For e = 6 and q = 5 take u = (Q−3)/2.

Each pair consists of units and the interval contains just one admissible integer, 1. Finally for e = 2, q = 3, a ≥ 2 take u = 1 and u′ = (3^(a−1)+4+3(−1)^a)/2. Both are odd units. The count adds only 1, since in the borderline case a = 2 the other odd integer 3 is excluded. This checks the only exceptional family relevant to this application.

## Independent computations

These are finite checks. The arithmetic arguments above do the work beyond the ranges tested. The separate scripts used for this review are in the temporary working directory.

| Test | Result |
|---|---|
| `qterms.py`, sampled primitive pairs at every odd squarefree level 5 through 999 | 16,080 exact signed identities, including 3,440 half-integral first terms. All 16,080 quarter comparisons matched, including 1,990 nonunit inputs. |
| `qpaths.py`, 11 primes congruent to ±1 modulo 16 and nine composite levels | 10,770 exact unweighted path identities and 1,163 weighted path and second-difference comparisons passed. Of those, 529 gave P ≡ 8 modulo 16. |
| `qseq.py`, normalized coefficients P ≤ 144, odd indices 5 through 253 | 535 pairs, 66,875 cases. The plus factor retained a nonsquare after removing all earlier and discriminant primes. All 18,600 sampled symbols agreed, including 4,314 nonunit x. |
| Same script for the doubled conductor, all indices 5 through 253 | 529 pairs, 131,721 cases. The selected norm retained a nonsquare. All 27,888 sampled symbols agreed including 933 nontrivial infinity signs. |
| `qparity.py`, every even M from 10 through 100,000 | 49,996 square-case pairs and 14,377 admissible extra-prime pairs passed the parity, sign and inverse-lift checks. |

The sequence test recovered the positive plus norm at odd m by taking the exact square root in V_m + 2H^m = (P+2H) times the product of the squared plus norms at nontrivial divisors of m. Here V is the sum of the powers of the characteristic roots. At even n the test divided U_n by the earlier homogeneous factors at proper divisors. It also checked coprimality of the surviving factor with the complementary quotient of U_n. This directly tests the desired choice of sign, which differs from the minus factor tested by `even/check.py`.

**Scope.** The first result concerns odd indices only. The second requires the positive square root of Q to be 2 modulo 4. None of these checks supports dropping those assumptions.
