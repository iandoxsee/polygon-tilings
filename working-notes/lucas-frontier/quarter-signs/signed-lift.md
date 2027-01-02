# Beyond a square divisor of a Lucas term

[Exact local test](Digit30.lean) · [Outside witnesses](External30.lean) · [Both coefficients](Projective30.lean) · [Recovery](Exact30.lean) · [Audit](audit30.md) · [Angular ranges](geometry30.md) · [Checks](signed-lift-checks.txt)

## The question and the answer so far

Let $P,Q$ be nonzero coprime integers with $P^2\ne4Q$ and $P^2\ne Q$. Start $U_0=0,\ U_1=1$ and set $U_{j+2}=P U_{j+1}-Q U_j$. A primitive prime first appears at $n$ among the positive indices and misses the discriminant $P^2-4Q$. Write $T$ for the product of the primitive prime powers at $n$, keeping their full multiplicities. The desired assertion is that $T$ is never square for $n>30$.

The [previous recovery argument](half-depth.md) makes a proposed counterexample look very rigid. If $m>8B^2$ where $B=\max(P^2/4,|Q|)$, the residue of $Q/P^2$ modulo $m$ determines at most one admissible ratio up to that height. **A small ratio really can pass its lift modulo $m^2$**, even if every prime in $m$ occurs to exactly twice its multiplicity in $m$. The [independent audit](audit30.md) exhibits this with $B=4$ and $m>10^6$.

The distinction is between $m^2\mid T$ and $m^2=T$. In the first case the quotient may supply an odd witness. This round gives a way to force such a witness from one more digit, an exact recovery condition for a proposed full square, and a bound of four possible $Q$ values per primitive residue class for fixed $P,n,T$, with no height restriction. These results use no ABC estimate. They leave open whether even one of those values can be an actual failure above 30.

## Keeping the sign of the last factor

Take the signed integer factors $F_j$ determined for $j>1$ by
$$
 U_j=\prod_{i\mid j,\ i>1} F_i.
$$
They are the homogeneous cyclotomic factors of the characteristic roots. Put
$$
 E=\prod_{i\mid n,\ 1<i<n} F_i,\quad
 g=\gcd(n,|F_n|),\qquad T=|F_n|/g .
$$
By [the earlier exact factorization](Audit28.lean), $|E|$ is the lcm of $|U_{n/q}|$ for prime $q\mid n$. The signed version is needed when $Q$ changes, as the real signs can change. [Inherited30](Inherited30.lean) proves existence and transport of these integer factors.

At $n>30$ we have $F_n=cT$ where $c$ belongs to a set $\mathcal C_n$ of size at most four. It consists of $\pm1$ and possibly $\pm r$ for the unique prime $r\mid n$ such that every divisor of $n$ coprime to $r$ is at most $r+1$. Indeed each index prime dividing $F_n$ satisfies that restriction and occurs to exponent one. See [small_set](Digit30.lean) and [four](External30.lean).

## A test that forces a witness outside the marked primes

Start with any admissible seed $(P,Q)$ and any $m\mid T(P,Q,n)$. Change $Q$ to an admissible $S\equiv Q\bmod m$, holding $P$ fixed. Suppose the square lift passes. Read one more digit $b$ from
$$
 U_n(P,S)\equiv m^2 b \pmod{m^3}.
$$
If the odd-multiplicity rule fails at $(P,S,n)$, then for some **single** $c\in\mathcal C_n$ and integer $y$,
$$
 \boxed{\quad b\equiv E(P,Q,n)\,c\,y^2\pmod m.\quad} \tag{1}
$$
When $b$ is coprime to $m$ and (1) has no solution, an odd witness must exist **outside** the marked primes. This includes any number of marked primes and repeated powers. The seed can equal the actual pair.

To prove this, each prime dividing $m$ keeps its first rank, so every earlier term of positive index below $n$ is a unit modulo $m$. Inducting on the divisor products proves $E(P,S,n)\equiv E(P,Q,n)\bmod m$. In particular the signed inherited factor is a unit. At each prime of $m$, $U_n$ and $T$ have equal valuations. Thus $m^2\mid T(P,S,n)$. In a failure $T(P,S,n)=m^2 y^2$. Substitute in $U_n=E cT$ and cancel $m^2$. If $b$ is a unit, every prime dividing $m$ occurs at exactly twice its exponent in $m$, so none can be the odd witness. Lean checks this entire implication in [next_class](Digit30.lean) and [outside](External30.lean).

**A small example.** At $(P,Q)=(3,2)$, $U_j=2^j-1$. Take $n=364$ and $m=1093$. Here $B=9/4$, $m>8B^2$, $m$ is primitive and $m^2$ divides the term exactly. Yet $T/m^2\equiv558\bmod1093$ and $558^{546}\equiv-1\bmod1093$. So this uniquely recovered pair passes the square lift and provably has an odd witness elsewhere. The [test script](digit30.py) computes the quotient through the lcm without factoring the remaining term. The example in [the audit](audit30.md) also shows the limit of this approach. Its corresponding remainder is a quadratic residue at the marked prime despite the presence of an odd witness.

### How many lifts does the test exclude?

Fix $k$ distinct marked primes at the same rank and the desired exact even multiplicity $2e_p\ge2$ at each. Take $m=\prod p^{e_p}$. At each prime the leading nonzero digit of $U_n/p^{2e_p}$ takes each of the $p-1$ nonzero values equally often as the coefficient traverses the exact-depth lifts modulo $p^{2e_p+1}$. This follows from the [permutation theorem](Permutation29.lean). Passing to $b$ only rescales by a square unit there. The Chinese remainder theorem makes the choices independent. All classes have admissible representatives since the marked primes miss $P$.

Consequently the square or nonsquare pattern of $b/E$ takes all $2^k$ values equally often. Only the patterns of $\mathcal C_n$ can survive. The proportion of exact even lifts still eligible is at most $\min(1,4/2^k)$. For $k=10$ this rejects at least $1020$ out of $1024$ patterns. If $c$ is fixed in advance, only one pattern can match that value. These are local counts over lifts, **not** a density claim for the tiny representatives selected by reconstruction. A count over unrestricted lifts cannot substitute for a contradiction on that restricted set.

### A simultaneous construction without a large height threshold

For every finite set of indices above 30 and every finite list of primes, there is an entire arithmetic progression of second coefficients, with any fixed nonzero first coefficient, that forces an odd witness outside the list at each requested index. We can even keep the residues of an admissible seed modulo the listed primes. This version uses only local arguments. It is weaker in the number of indices than [escape](Escape29.lean), which uses the effective coefficient theorem for all indices at once.

For each requested $n$ select a distinct fresh prime $p\equiv1\bmod 8n$ outside the list and coprime to $P$, by Dirichlet's theorem. Take $z$ of order $n$ in $\mathbb F_p^\times$ and set $Q\equiv P^2z/(1+z)^2\bmod p$. The roots are $Pz/(1+z)$ and $P/(1+z)$, so $p$ is primitive at $n$. Lift the seed to admissible integers by CRT. Each $c\in\mathcal C_n$ is a square modulo $p$ by quadratic reciprocity, including the signs and any factor two. Choose $b/E$ nonsquare modulo $p$. [Progression](External30.lean) realizes that digit in a whole class modulo $p^3$, forces $p$ to occur exactly twice, and forces another prime to odd multiplicity.

At the listed primes use the [earlier simultaneous prescription](PrescribedRanks29.lean) to make any relevant primitive multiplicity two. Combine all local conditions by CRT, also preserving the seed modulo $P$. Only finitely many inadmissible values need to be discarded, or fix an additional residue to avoid those values. Primes marked for other requested indices have their own unique first ranks. This proof also allows arbitrarily large positive and negative second coefficients. The auxiliary-prime selection and assembly here are on paper.

## A comparison valid when both coefficients vary

Let $p\mid T(P,Q,n)$ be prime. Let $(R,S)$ be another admissible pair with $p\mid SP^2-QR^2$. Write $F_n(P,Q)$ for the signed factor above and let $\varphi$ denote Euler's totient. For **every** $j\ge0$ the [projective theorem](Projective30.lean) gives
$$
 p^j\mid SP^2-QR^2
 \quad\Longleftrightarrow\quad
 p^j\mid P^{\varphi(n)}F_n(R,S)-R^{\varphi(n)}F_n(P,Q).
$$
This continues beyond the precision at which either term vanishes modulo $p^j$. For fixed first coefficient the signed layer preserves the exact power of $p$ dividing the coefficient difference. To see the nontrivial implication, assume congruence of the coefficients through depth $j-1$. Transport of $E$ gives agreement there too. Multiplication by $F_n$, divisible by $p$, gains the missing digit. Agreement of the signed factors through depth $j$ now gives agreement of the Lucas terms, hence of the coefficients by the earlier distance theorem. The reverse implication cancels the inherited unit. For unequal first coefficients scale both pairs to first coefficient $PR$. This step uses a rank-based proof which remains valid for the scaled, possibly noncoprime pairs.

For fixed $P,n$ and fixed target $T$, within any one primitive residue class modulo just **one** prime $p\mid T$, there are at most four possible $Q$ over all heights. Indeed for fixed $c$ the signed layers would agree exactly, forcing the second coefficients congruent to every depth, hence identical. Lean checks [rigidity](Rigid30.lean) and [at_most_four](Exact30.lean). The comparison also applies to two different proposed square roots. Their signed values $c_1m_1^2,c_2m_2^2$ must reproduce the precise divisibility of the determinant after scaling.

## Testing a proposed full square

Suppose $T=m^2 D$. Use the actual signed correction $c$ and earlier factor $E$. At any depth $a\ge1$,
$$
 U_n\equiv cE m^2\pmod{m^{2+a}}
 \quad\Longleftrightarrow\quad D\equiv1\pmod{m^a}.
$$
If $D\equiv1\bmod H$ is independently known, $(H,m)=1$, and $T<m^2(1+Hm^a)$, this test is equivalent to $D=1$. Lean proves [exact_window](Exact30.lean). [The audit](audit30.md) explains additional congruences and the danger of arbitrary sign choices.

In a genuine full square $D=1$ these digit tests all pass by definition. The remaining problem is to control the digit of the **recovered small rational number** before assuming that equality. The new restrictions force witnesses in whole progressions but still allow a single unknown candidate, and the marked prime set itself could be small.

## Verification

[Check log](signed-lift-checks.txt) · [Reproduction script](check-signed-lift.sh) · [Geometric proof and independent checks](geometry30.md). The arithmetic implications, exact comparison and cardinality bound are Lean results. The count over lift patterns and simultaneous construction combine those results with classical facts on paper. The Python checks compare the digit test to exact recurrence and lcm computation in 660 cases over every index from 31 to 250, and verify two blocks of 25 consecutive indices using one shared coefficient per block. No sample count is used to prove an infinite claim.
