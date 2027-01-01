# Exact tests for the two exceptional sets

[Lean](ExceptionAudit.lean) · [Independent numerical audit](exception-audit.py) · [Log](exception-audit.txt)

Take coprime integers $P,Q$, $n>12$ and $U_n\ne0$. The target concerns admissible pairs and $n>30$. No height inequality is used in this file.

## A recurrence-only layer

Define
$$
 C=\operatorname{lcm}_{q\mid n,\ q\text{ prime}} |U_{n/q}|,\qquad A=|U_n|/C.
$$
This avoids the divisor-product identity left as an input in [SquareClass](SquareClass.lean). Each term divides $U_n$ by the addition formula, so $C$ does too. Also $C$ divides the product of the terms and each term divides $C$. These are exactly the divisibilities used by the formal proof. We do not need to identify $A$ with a cyclotomic polynomial.

Call $r$ a candidate if it is a prime divisor of $n$ with $n/r^{v_r(n)}\le r+1$. The [existing uniqueness lemma](single-twist.md) gives at most one for $n>12$.

**Theorem** (`exact_tests`, Lean checked). In this range

* The odd-multiplicity rule fails exactly when $A$ is a square or $rA$ is a square for a candidate $r$.
* The multiplicity-one rule fails exactly when every prime $p\mid A$ with $p\nmid n$ satisfies $p^2\mid A$.

The second condition permits exponent three. The first condition forces all off-index exponents to be even. The same criteria hold for the absolute value of *any* layer satisfying the three divisibilities in [SquareClass](SquareClass.lean), as shown by `odd_layer` and `simple_layer`. In particular one may apply them to the signed homogeneous cyclotomic factor once its product formula is known.

**Why a single candidate suffices.** For $p\mid A$, let $d$ be the first positive zero index modulo $p$. Its multiples are exactly the zero indices, and $d\le p+1$, including ramified primes. If $q\ne p$ is a prime of $n/d$ then $p\mid U_{n/q}$. The first-order lifting identity shows that $U_n/U_{n/q}$ is prime to $p$, contradicting $p\mid A$. Thus $n/d$ is a power of $p$. If $p\mid n$, its prime-to-$p$ complement divides $d$, as required. If $p\nmid n$, it is primitive away from the discriminant. Conversely every primitive prime away from the discriminant misses $n$ by [LucasRank](LucasRank.lean) and its exponent in $A$ is unchanged.

## A real discrepancy between the goals

The kernel-checked example `split_example` is
$$
 (P,Q,n)=(29,221,18),\quad \Delta=-43,\qquad
 A=5\,735\,339=179^3.
$$
It is admissible since $P^2/Q-2$ is a rational noninteger, which cannot be the trace $g+1/g$ of a root of unity. The only primitive prime is 179. It has odd multiplicity and fails simplicity. This example is below the proposed cutoff. At $n=48$, Fibonacci has $A=2206=2\cdot1103$. Here 2 returns even though 3 is the largest index prime. An unconditional largest-prime rule would lose this case.

**Size bounds.** Lean checks that any disagreement requires $p^3\mid A$ for some prime $p\ge n-1$ missing $n$. This proves equivalence when $A<(n-1)^3$.

There is a further useful test on paper. Strip from $A$ every power of every prime dividing $n$ to get $R$. Each prime $p$ left satisfies $p\equiv\pm1\pmod n$ by Frobenius on the root ratio, whose order modulo $p$ is $n$. Since $p$ is odd, put $L=n-1$ for even $n$ and $L=2n-1$ for odd $n$. All remaining primes are at least $L$. Then
$$
 R<L^5\quad\Longrightarrow\quad
 \text{a primitive prime occurs once}\ \iff\
 R\text{ is neither a square nor a cube}.
$$
Indeed, failure for a nonsquare requires some odd exponent at least three. Any other prime costs at least two further factors, and any larger odd exponent costs at least five factors on its own. Thus the only possible nonsquare failure in this range is one prime cubed. This argument needs no factorization of $R$.

## Obstacle to a uniform finite list of congruence tests

For any fixed finite set of moduli choose $M$ divisible by all of them. With $P=1$, take arbitrarily large $|Q|$ divisible by $8M$, either positive or negative. These pairs are admissible by the same trace argument. The recurrence gives $U_j\equiv1\pmod{8M}$ for every positive $j$. By induction on the divisor-product formula every signed cyclotomic layer is also 1 modulo $8M$. In particular each layer is a square in every tested local field by Hensel lifting. One can include all primes of $n$ among the tests at any fixed index. Hence finitely many fixed local square tests cannot exclude the untwisted case over all coefficients. This leaves room for moving primes, descent and global size arguments.

## Reproduction

With Lean 4.24.0 and Python 3.10 or later, run `sh exception-audit.sh`. The numerical audit compares the LCM quotient with signed divisor recursion and with removal of all primes occurring earlier or in the discriminant, directly from the recurrence. It also tests the observed old factor, including its exact exponent, and the Frobenius residue condition. The local-field and fifth-power arguments above are mathematical proofs on paper. The numerical scan checks the resulting criteria in a finite box.
