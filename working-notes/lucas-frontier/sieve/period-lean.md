# Exponent classes in the grid test

The [grid calculation](grid.md#4-a-finite-test-for-every-exponent) compares infinitely many exponents by keeping track of one residue. The two uses of this residue require different proofs.

## Moving endpoints

Write $N=mX$, where $X=p^{b+1}$ and $p$ is odd. For positive $a,q$ the count for label $i$ uses the interval open on the left and closed on the right with endpoints

$$
   \left\lfloor\frac{i m X}{2aq}\right\rfloor,
   \qquad
   \left\lfloor\frac{t(N/p)}2\right\rfloor.
$$

The first endpoint modulo $m$ depends only on $X\bmod 2aq$. Multiplying a congruence by $m$ gives the extra factor $m$ needed before dividing by $2aq$ and taking the floor. If $q\mid m$, the alternative expression with numerator $i(m/q)X$ and denominator $2a$ also works.

The second endpoint uses the actual power. Since $N/p$ is $m$ times an odd number, it reduces to zero for even $t$ and to $\lfloor m/2\rfloor$ for odd $t$. A substitute residue need not have the required factorization.

[GridPeriod.lean](GridPeriod.lean) proves both reductions and cancellation of complete periods for an additive counting function whose sum over one period is zero. [GridCount.lean](GridCount.lean) proves equality of the whole sum over any finite set of labels with $ip<aqt$. The theorem `totalPeriod` assumes the periodicity and zero-sum properties of the individual filters. In characteristic two, an even number of selected positions gives a zero sum.

## Signed inverses

[GridSignLift.lean](GridSignLift.lean) starts with integers $a>0$, $H\ge3$ and the signed inverse equation

$$
   -qH<2x<qH,\qquad qH\mid(a+cvH)x-1.
$$

Its theorem `signedCriterion` gives the equivalent conditions

$$
  ax=1+kH,\qquad -aq\le 2k<aq,\qquad q\mid k+cvx.
$$

The lower bound on $k$ is inclusive because of the positive one in the first equality. If $H'=H+2aqd\ge3$, keep $k$ and take $x'=x+2kqd$. This preserves the parity of $x$ and its residue modulo $q$. The same construction in reverse gives equivalence, including when no inverse exists. The theorem `exponentBit` specializes this to $H=hX$ and $H'=hY$ with $X\equiv Y\pmod{2aq}$.

The module does not certify the reduction of a Lucas failure to a list of these tests, the individual counting filters, or the C++ search. Those are separate obligations.

Run `bash verify_period.sh` beside the Lean files. The script defaults to the project at `../../lean` or uses `LUCAS_LEAN_DIR`. With Lean and mathlib already on the paths, use `LUCAS_PREBUILT=1`. [PeriodChecks.lean](PeriodChecks.lean) audits the 14 named results and three additional [reflection lemmas](adaptive-layer.md).

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, formalization and verification.
