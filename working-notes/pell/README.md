# Primitive divisors of odd multiplicity and square relations among Pell numbers

**Ian Doxsee · Manuscript for independent review**

[Read the manuscript](main.pdf) · [TeX source](main.tex) · [Verification code](anc/) · [Run log](checks.txt)

The author used Astra 6.3 extensively for mathematical exploration, proof development, implementation, checking and writing. The disclosure on page 29 also describes assistance from ChatGPT and Codex. The manuscript and computations are offered for independent scrutiny. No external endorsement, formal verification or determination of priority is claimed.

## What the paper proposes

Theorem A gives the sharp threshold 31 for the Pell case of [Granville’s conjecture in Section 7](https://doi.org/10.4064/aa155-4-7). At every index above two except 7 and 30, some prime occurs for the first time with odd valuation. The theorem permits valuations greater than one. Theorem B then describes all finite square products, including indices that divide each other. The nontrivial relation after removing the square terms at 1 and 7 uses the seven other divisors of 30.

The [earlier Pell manuscript](https://github.com/iandoxsee/primitive-pell-squares/blob/de855f17db2061eaa3ca7872636b8e789edb8809/paper/main.tex) addressed squares among the cyclotomic factors. An old prime can survive in such a factor. For instance, 3 divides both the fourth term and the twelfth cyclotomic factor 33. The additional question is whether removing that one prime could leave a square. All required parts of the earlier proof are included here, with the sign argument revised to treat both possibilities.

## Reading paths

| Focus | Pages | What to check |
| --- | --- | --- |
| The statements and elementary reduction | 1–3 | Order modulo an odd prime, the unique possible old prime, and the extra divisibility in Lemma 1. |
| Transfer to the sign tests | 4–8 | In Proposition 3 compare the two denominators before pairing the numerator rows. Check the case where the old prime divides the repeated part of the index. |
| Floor certificate and conversion | 8–10 | The action of the level-16 subgroup, the eight base columns and the 915 generators in Lemma 4. |
| Dedekind sums and modular units | 10–15 | The exact sign in (4.1), prime levels in Lemma 6, cancellation of the path length term, the logarithmic eta multiplier and bounded denominators. |
| From the tests to the contradiction | 15–22 | The period-nine and period-ten calculations, the opposite lifts in Section 7.3 including nonunits, and the four congruences at radical 15. |
| Consequences assuming Theorem A | 22–23 | Divisor inversion, associated Pell numbers after projecting away from the class of 2, and the criterion for powers of two. |
| One odd prime in the index | 23–28 | Appendix A retains the estimates and lifting argument. Appendix B is an optional second proof using Lemma 6. Either route supplies Proposition 12. |
| Arithmetic tests and sources | 28–30 | Appendix C derives the direct Jacobi formulas. The computation notes distinguish proof certificates from finite comparisons. |

For readers familiar with the earlier manuscript, the main additions are Sections 1.2, 2.3, 4.2, the prime-level argument throughout Section 5, the swap calculation in Section 7.3, the prime-level application in Section 8, Section 9 and Appendices B–C. The old case with no inherited prime now also uses local valuation parity and reciprocity. It does not require a separate global square-root argument.

## Reproducing the results

The manuscript is a single file with an inline bibliography. From this directory, compile with a standard TeX Live installation providing AMS classes, Latin Modern, booktabs, microtype, geometry and hyperref.

~~~sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

Python 3.10 or later with assertions enabled is sufficient for every check. Only the standard library is used. From this directory, run the two certificates for the proof via Appendix A.

~~~sh
python3 anc/check-basics.py
python3 anc/check-sparse.py --short
~~~

The two programs are unchanged from the earlier manuscript. The first verifies the floor identity by checking 7,328 base and generator comparisons. The second verifies 26 starting implications and 1,326 lifting stages. The final modulus has at least 354 bits. The alternative proof in Appendix B uses only the first certificate. The larger run without the short option is unnecessary.

To run all seven checks, including the two certificates, use the command below. The full log is included in [checks.txt](checks.txt). The Python version line can differ.

~~~sh
sh anc/run.sh
~~~

| Additional check | Scope of the recorded run |
| --- | --- |
| [first_appearances.py](anc/first_appearances.py) | Strips primes shared with earlier terms using only recurrence and gcd. Among indices 3 through 8,192 only 7 and 30 have square new parts, 169 and 961. Direct comparison with every preceding term agrees through 128. |
| [rank.py 8192](anc/rank.py) | Ordinary quadratic characters give 8,189 independent rows. Three disjoint relations give the matching upper bound. The argument is independent of the sign computations. |
| [twist.py](anc/twist.py) | Reuses the local symbol code for the denominator comparison. The 295 primes congruent to 1 modulo 8 below 10,000 give 885 cases for exponents 1 through 3. Two larger examples are also included. |
| [direct_signs.py](anc/direct_signs.py) | Uses Appendix C without the local table. Includes 147 comparisons, 104 full lift identities with 32 nonunits, and 5,290 individual higher-row evaluations. |
| [prime_checks.py](anc/prime_checks.py) | Checks 22,450 unit positions at 96 odd primes through 509, 555 exact path pairs, 336 series coefficients and the optional appendix’s operator calculations. |

The two tests to 8,192 support their respective finite statements. They do not supply the step from finite to unrestricted indices. The sign, path and series samples can expose implementation or algebra errors without determining the truth of the corresponding uniform statements.

## Literature boundaries

The comparison with Granville distinguishes his parameter range from the Pell parameters. Section 1 credits earlier pairwise and coprime-index work. The comparison with Le relies on an indexed English summary, and that with Ercan on the deposit abstract. The full statements and proof of the latter, including its height input, merit direct comparison before making any historical assessment. Neither item supplies a premise of the proof. The modular-unit argument follows the method credited to Lägeler and Ogg in Section 5.
