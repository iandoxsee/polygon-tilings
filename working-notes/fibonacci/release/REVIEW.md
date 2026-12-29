# Questions for independent review

The claim to compare against prior work is **one new prime of odd valuation away from the discriminant at every index at least 13, uniformly for coprime odd parameters of positive discriminant**. No lower bound on the prime and no guarantee of exponent one is asserted.

## Closest results located

* [Granville, Theorem 3 and §7](https://arxiv.org/abs/1212.6306) proves the positive-discriminant case with second coefficient 2 modulo 4 for all indices from 7 onward. The sign change between the two conventions preserves this congruence. Section 7 asks the eventual question more generally and explicitly discusses the odd coefficients and Fibonacci. In this package 13 is a sharp uniform threshold for the odd case.
* [Bilu, Hanrot and Voutier](https://doi.org/10.1515/crll.2001.080) give primitive divisors beyond index 30 for Lucas and Lehmer numbers. A primitive divisor could occur to even order.
* Ribenboim and McDaniel study [square terms](https://doi.org/10.1006/jnth.1996.0068) and McDaniel and Ribenboim study [square classes](https://doi.org/10.1006/jnth.1998.2280). The obstruction here survives multiplication by any selection of earlier terms. Even a classification of all square products would not by itself force a new prime at every index.
* [Kym](https://arxiv.org/abs/2605.24909) treats coprime-index products. [Riasat](https://arxiv.org/abs/2611.20650) studies multiplicity one for almost all indices assuming abc, and gives results for special indices. An almost-all assertion leaves room for an infinite exceptional set.
* Searches of arXiv, Crossref, zbMATH and references around Granville did not locate the exact uniform statement. This is a preliminary comparison. Coverage of older papers and recent preprints is incomplete. No priority claim is intended.

## Suggested checks

1. Compare the recurrence and valuations in Check.lean with the intended question. In particular, are the discriminant exclusion and use of absolute values correct for both signs?
2. Read §§2–3 independently of the Lean proof. Check the multiplicity of the extra prime ideal and the passage between adjacent levels at 3. The matrix proof in Lean cannot validate each Hilbert-symbol calculation in the text.
3. Check the orientation and factors of two in (10)–(11) against the two worked examples. Then check the reduction to finite differences in §7.
4. For a formal review, rebuild in a clean environment, check the printed axioms, inspect Replay.lean and compare the final theorem with the separate reader statement.

The [earlier draft](https://github.com/iandoxsee/polygon-tilings/blob/7f0f408f3536e7f03b5b915bd03cacd97ca7a8fe/working-notes/fibonacci/unrestricted.md) records an optional modular ending. The current proof uses the finite ending alone. Its older descriptions of partial formalization are superseded.
