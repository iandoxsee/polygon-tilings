# Lean checks for first appearances of primes

**Partial formalization · Lean 4.24.0 and Mathlib v4.24.0.** This package checks seven parts of the [working notes](../README.md). The full Pell, Fibonacci and Lucas classifications remain research proposals. Ian Doxsee used Astra 6.3 extensively in the underlying research. ChatGPT and Codex assisted with the mathematics, code, formal proofs, tests and exposition.

## A finite check with an infinite conclusion

Start at either 76 or 181 on the circle. Move one place clockwise for each factor of 3 in the index multiplier and one place back for each factor of 5. The bottom number at each stop is the value of a polynomial used to test whether a square is possible. No matter how many steps we take, that number is a nonsquare modulo 257.

![Eight possible traces and the nonsquare output at each stop](../lucas-even/cycle.svg)

In [Conic.lean](FirstPrimes/Conic.lean), the theorem `nonsquare` proves this for every pair of nonnegative exponents. It uses `V_mul` to connect the steps to the actual recurrence. The diagram gives the exact directions, while the proof needs only closure under both steps. Applying it to the integer sequence still requires the normalization in [the even-parameter note, §§4–5](../lucas-even/README.md).

## What the checker proves

| Source and main declarations | Checked statement | Remaining work in the manuscript |
| --- | --- | --- |
| [Denominators](FirstPrimes/Denominators.lean) · `first_term`, `cube`, `unbounded` | An integral series starting at 1 with odd first nonconstant coefficient cannot have a rational square root with a common denominator. This also holds for the cube, at any first exponent. A separate version handles any odd coefficient in odd degree. | [Pell §5](../pell/main.tex) and [Fibonacci VII §3](../fibonacci/Fibonacci.md) still need the modular construction, the boundedness input and the identification of the leading term. |
| [Adjacent](FirstPrimes/Adjacent.lean) · `vanishes` | At odd period divisible by 3, the specialized four-term identity, symmetry on units at 3, negation, doubling and the base value force the affine bit to vanish off the multiples of 3. | Derive the hypotheses from the actual divisor sums, then check the path argument in Fibonacci VII. |
| [Recurrence](FirstPrimes/Recurrence.lean) · `jump`, `U_mul`, `V_mul`, `transfer25`, `transfer50` | Sampling every mth term changes the coefficients to $V_m$ and $-(-C)^m$. The identities are valid over any commutative ring, without division. | Identify the relevant factors as cyclotomic atoms and prove the rank and valuation statements. |
| [Index25](FirstPrimes/Index25.lean) · `index25`, `index50` | In the integral polynomial quotient for the degree-ten equation, neither $P^2+C(2-\theta)$ nor $P^2+C(2+\theta)$ can be a square or $2+\theta$ times a square for odd $P$ and $4\nmid C$. | Identify the quotient with the full ring of integers and justify the global passage from a norm to one of the forbidden equalities. |
| [Powers](FirstPrimes/Powers.lean) · `both`, `polynomial25`, `polynomial50`, `lost_hypothesis` | The polynomial identities give the relevant recurrence factors. The two local exclusions persist under substitution at every power of five for odd coefficients. An explicit example shows the even-coefficient issue. | The substituted parameters still need the global number-field and prime-divisor arguments. |
| [LocalNorm](FirstPrimes/LocalNorm.lean) · `imprimitive`, `obstruction` | With the stated residue map and trace hypotheses, clearing an even denominator forces both coordinates to be even. An odd trace rules out an integral solution. | Instantiate these hypotheses at the actual completion and supply the Hilbert reciprocity argument in [the audit, §§4–5](../lucas/audit/audit.md). |
| [Conic](FirstPrimes/Conic.lean) · `orbit_all`, `nonsquare` | The modulo-257 obstruction above holds at every $3^i5^j$. | The integer normalization and the broader reduction to exceptional families remain on paper. |

The formal series proof uses descent. If a common denominator is even, the square of the cleared series is zero modulo two. A power series over the field with two elements has no nonzero element with square zero. Every coefficient is therefore even and we can halve the denominator. With an odd denominator, the first positive coefficient of the square must be even. This gives the needed contradiction without computing every binomial valuation.

## Reproduce

With [Elan](https://lean-lang.org/install/) installed, run these commands in this directory. Fetching the Mathlib cache requires internet access on first setup.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean > local-axioms.txt
diff -u axioms.txt local-axioms.txt
~~~

[Audit.lean](Audit.lean) requests axiom dependencies for all 47 public theorems and lemmas. [The saved output](axioms.txt) contains only `propext`, `Classical.choice` and `Quot.sound` or subsets thereof. The project uses no proof placeholders or native decision procedure. A successful build checks the precise statements in the files. It cannot certify that a manuscript supplies the hypotheses of those statements.

**Next priority.** Check the reduction from a square norm or five times a square norm to an integral square or a unit multiple at conductor 25. That would connect the verified recurrence factors to the verified local exclusions at both indices.
