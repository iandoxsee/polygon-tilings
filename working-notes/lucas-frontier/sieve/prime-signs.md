# Combining the shifted sign tests with the two shallow centers

**Synthesis of the proof drafts.** At a prime $p\ge17$ take $K=\mathbb Q(\zeta_p)^+$ and $\eta_i=\zeta_p^i+\zeta_p^{-i}$. Use the [Lucas hypotheses and witness definition](two-masks.md#4-implications-for-lucas-sequences). At indices $p,2p$ respectively set $s=1,-1$, $z=s(P^2/Q-2)$. Suppose $P,Q$ are odd. Define
$$
 c=\pm1,\qquad c\equiv sQ\bmod4,\qquad
 V_i=sQ(z-\eta_i)/(1+c\eta_i).
$$
These $V_i$ denote adjusted factors locally in this note.

**At failure all signs of $V_1$ agree.** This includes every possible angle and needs no rank or class-number condition. The earlier [two-mask applications](two-masks.md#5-odd-coefficients-and-moving-the-cutoff) had bounds of $4p/9$ and $p/3$ for the two shifted cutoffs. The improvement comes from reusing the earlier translated sine tests. The interval proof is already in those notes.

To check the interface, all $V_i/V_1$ have even valuations by the [norm argument](half.md#the-field-and-the-initial-test), including at the unique place over $p$. The twists are units by factorization into cyclotomic sine quotients. Also $V_i\equiv-1\bmod4$ since $P^2-2Q\equiv-1\bmod4$. Hence the ratios are squares modulo four. Pair any ratio with any unit by quadratic Hilbert reciprocity. The finite contributions vanish, including those at two by local unramifiedness. Thus the scalar product of the signs of $V_1$ with the signs of a unit is unchanged on translating the unit by any multiplier.


In decreasing trace order the negative signs form, up to complement, the interval between the cutoff at $z$ and the cutoff at $-c$. The latter is $\lfloor p/3\rfloor$ or $\lfloor p/6\rfloor$. Taking the odd sine units of indices $3,5,9$ gives precisely the constant-translate hypothesis in [sectors](sectors.md). The [lower third](dyadic.md#lower-third) excludes a different cutoff at or below $\lfloor p/3\rfloor$. For reference one third use [the next sector](sectors.md#reference-at-one-third) and [the last sector](thirds.md). For reference one sixth use [the two-list proof](sixths.md). Thus the cutoffs agree. This also excludes real roots for these odd coefficients since their cutoff is an endpoint.

**Consequences.** If the ordinary class number of $K$ is odd, every ratio above is square. Indeed the quadratic extension is unramified at finite places and split at all real places. Apply the ordinary Hilbert class field theorem. Alternatively, [a single square ratio](cycle.md#6-a-single-ratio-can-suffice) for a multiplier generating a subgroup of power-of-two index gives all ratios without a class hypothesis. Establishing that first square remains a separate problem.

For odd $P$ and $Q\equiv5,7\bmod8$ the two centers have depth two. Under either sufficient condition above, failure is excluded in the following cases.

| Sign of center | Index | Reason |
|---|---|---|
| $-1$ | $p$ for $Q\equiv5$, $2p$ for $Q\equiv7$ | [Paired conjugates](paired.md), every $p\ge17$ |
| $+1$ | $2p$ for $Q\equiv5$, $p$ for $Q\equiv7$ | [Earlier obstruction](plus.md) and [four-term cycle](cycle.md) together exclude 34 of 48 invertible classes modulo 144. See also [coefficient constraints](cycle.md#5-the-coefficient-constraint-removes-five-more-residues) and [three-term cycle](triangle.md). |


![A four-term cycle controls signs by alternating extrema.](cycle.svg)

The 34 classes refer to a rational square-ratio obstruction before using the special form of the Lucas coefficients. The [all-coefficient criterion](plus.md#4-putting-the-centers-together) for $p\ge29$ retains inertness and full digit rank because other depths need those inputs. After the two cycles it leaves [22 candidate lifts modulo 720](triangle.md). The tests count residue classes and give no assertion of density among primes satisfying the field hypotheses.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in checking and writing this synthesis. These implications are paper arguments pending independent review.
