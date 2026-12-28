# The sign comparison in the Lucas proof

**Proved in Lean.** [Unrestricted.reciprocity](FirstPrimes/Unrestricted.lean) supplies the premise of the following implication. Read the [proof guide](proof.md) for the direct matrix argument.

```lean
FirstPrimes.ExplicitComparison.target :
  FirstPrimes.ExplicitComparison.Reciprocity → FirstPrimes.LucasTarget.Target
```

The [input](FirstPrimes/ExplicitComparison.lean) is an equality of two signs. The [conclusion](FirstPrimes/LucasTarget.lean) asks for a single prime with three properties. It first divides the sequence at the requested index, avoids the discriminant, and divides the term to an odd power. This holds for all $n\ge13$ when $P,C$ are odd and coprime, $P>0$, and $P^2+4C>0$. There is no limit on the number or multiplicities of the primes in $n$.

![Two signs computed independently at Fibonacci index 15](comparison.svg)

Why does comparing signs help? A square denominator cannot give a negative Jacobi symbol. A prime times a square permits a negative sign, but only in a pattern governed by the prime. The floor sums violate both patterns at the required levels. The identity lets us apply this obstruction to the actual Lucas factors.

## A second route

The [lattice proof](../fibonacci/lattice/README.md) proposes a derivation of the same identity using ordinary quadratic Gauss sums. Lean now verifies the implication from the [four specified phase evaluations](FirstPrimes/LatticeBridge.lean) to the identity and the target. Those additional evaluations are specific to the Gauss-sum approach. The completed proof bypasses them.

## The exact identity

Use $U_0=0,U_1=1$ and $V_0=2,V_1=P$, with the same recursion $X_{j+2}=P X_{j+1}+C X_j$. Put $n=2^a m$ with $m>3$ odd. Write $A_n$ for the positive last factor in $U_n=\prod_{d\mid n,\ d>1} A_d$. The Lean construction assigns each prime power to the first term it divides.

Set $r=2^{\max(a-1,0)}$, $b=V_{2r}$, and $v=C$ when $a=0$, otherwise $v=(-C)^r$. Take any integer $t$ with $b+vt\equiv0\pmod{A_n}$. **Lean proves that such a trace exists** and that $V_m(t,-1)\equiv2\pmod{A_n}$.

For odd integers $x,u$ with $m\nmid x$ and $\gcd(u,m)=1$, define

$$
E(x,u)=\operatorname{sgn}(u)\left(1+\sum_{j=1}^{\lfloor |u|/2\rfloor}V_{|x|j}(t,-1)\right).
$$

Take $Z=E(x,u)$ if $v\equiv1\pmod4$. If $v\equiv3\pmod4$, multiply this by $E(x(m+1)/2,u)$. The proved identity is

$$
\left(\frac{Z}{A_n}\right)=(-1)^{J_m(xu)+J_m(x)},\qquad
J_m(h)=\sum_{\substack{m/6<j<m/2\\(j,m)=1}}\left\lfloor\frac{hj}{m}\right\rfloor\pmod2.
$$

The symbol on the left is the ordinary Jacobi symbol. No square-class assumption, sign law, or assertion about primitive primes occurs in this identity. The manuscript proposes to obtain it by recognizing $A_n$ as a real cyclotomic norm, evaluating the unit in its cyclic quotient and comparing local symbols by Hilbert reciprocity. The Lean proof evaluates the norm and quotient action directly and uses [integer matrix reciprocity](FirstPrimes/IntegralQR.lean) for the comparison. The manuscript’s Hilbert-symbol calculation lies outside this proof.

## Follow the checked argument

| Step | What Lean verifies |
|---|---|
| [RankFactors](FirstPrimes/RankFactors.lean) | Constructs the divisor product and proves the nonsquare criterion without any factorization premise. |
| [SmallFactors](FirstPrimes/SmallFactors.lean) and [Sampling](FirstPrimes/Sampling.lean) | Proves the conclusion unconditionally for $2^a$ and $3\cdot2^a$ above the cutoff. At 20 it excludes five times a square. Decimation removes repeated primes other than three while keeping 25 available. |
| [ExplicitComparison](FirstPrimes/ExplicitComparison.lean) and [TraceUnits](FirstPrimes/TraceUnits.lean) | Constructs the trace and proves the finite-field identities used at the possible old prime. |
| [Window](FirstPrimes/Window.lean) and [JacobiReduction](FirstPrimes/JacobiReduction.lean) | Converts the comparison into equation (1), with its exception, by cancellation on the interval and reduction modulo that prime. |
| [DropThree](FirstPrimes/DropThree.lean), [PowerSigns](FirstPrimes/PowerSigns.lean) and [AllSigns](FirstPrimes/AllSigns.lean) | Removes a lone factor of three, handles powers of three, and connects every remaining case to the prime or composite contradictions. |
| [Assembly](FirstPrimes/Assembly.lean) | Joins the sign-law route to the exact target. The final declaration in [ExplicitComparison](FirstPrimes/ExplicitComparison.lean) supplies this law from the stated input. |

## Reproduce the checks

From this directory with the pinned Lean toolchain and Mathlib dependencies installed, run

```sh
lake build
lake env lean CheckScope.lean
lake env lean Audit.lean
lake env lean Statements.lean
lake env lean --run Replay.lean
cd ../fibonacci/target-audit
python3 signed.py
```

[CheckScope.lean](CheckScope.lean) checks the unconditional conclusion again in terms of exact ranks and the minus-sign convention. It calls the two unconditional families directly and verifies both the illustrated sign comparison and the prime witness 61 at Fibonacci index 15.

[Replay.lean](Replay.lean) loads the external dependencies, then asks Lean's kernel to recheck the project declarations. It excludes compiler-generated unsafe recursion helpers and reuses same-name theorems of the same type already present in dependencies. See the [replay output](replay.txt), [axiom audit](axioms.txt), and [printed types and definitions](statements.txt). A hypothesis in a theorem's type does not appear in its axiom list. Always read the type.

The [signed test](../fibonacci/target-audit/signed.py) uses matrix powers and inclusion-exclusion to calculate the factor independently of the Lean construction. It checks three trace representatives per case. The [241,440 comparisons](../fibonacci/target-audit/signed-log.txt) include repeated residue classes. They provide a finite check of the formula.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the arguments, formalization, tests and writing.
