# Comparing cubic traces at powers of three

**Proof draft for independent review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\pmod4$ and $P^2<4Q$. Define $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$.

**Claim.** For every $a\ge3$ and prime $q>3$ satisfying
$$
 q\not\equiv\pm1\pmod{3^{a-1}},
$$
there is a prime outside the discriminant $P^2-4Q$ first dividing $U$ at $n$ and occurring there to odd order, for each of
$$
 n=3^a q,\quad 2\cdot3^a q .
$$

The exponent $a$ and the prime $q$ are both unbounded. The point is to solve a [two-prefix problem](descent.md) by using two different levels. The lower level forces the prefixes to end at a small list of rational cutoffs. At the top level traces of cubes and one relative norm calculation rule out every surviving combination. This works independently of the size of $q$.

![The lower field leaves two types of prefix. A cubic trace separates their possible lifts.](cube-trace.svg)

## 1. How a sign pattern determines a residue at two

For $l=3^b$ write $\zeta_l=\exp(2\pi i/l)$, $\xi_l=\zeta_l+\zeta_l^{-1}$, $K_l=\mathbb Q(\xi_l)$. At two the field is unramified and inert, with residue field $k_l$ of degree $l/3$ over $\mathbb F_2$. Indeed 2 generates the unit group modulo $3^b$ by lifting. Put $\sigma_u(\zeta_l)=\zeta_l^u$ for $u$ prime to 3. For any dyadic unit $D$ of $K_l$ use
$$
 d(D)=\frac{D^2-\sigma_2 D}{2\sigma_2 D}\bmod2\quad\text{in }k_l.
$$
This is well defined since $\sigma_2$ lifts Frobenius. It changes products to sums, commutes with conjugation, kills squares and sends $1+2x$ to $\bar x^2$. In particular the kernel consists of dyadic units congruent to a square modulo four. To see this, divide by the square of any lift of the square root of the residue. Such a unit defines a split or unramified quadratic extension at two, by the equation for $(1+\sqrt{1+4x})/2$.

**Sign principle.** If $D$ has even valuation at every odd prime and $d(D)=0$, its signs are all positive. Indeed pairing with any global unit by quadratic Hilbert reciprocity leaves only the real signs. The global unit signatures span all sign vectors by [the powers of three argument, §1](../interval/odd.md). Conversely, if its signs are all positive, then $d(D)=0$. Choose global units whose signatures form a basis. Their images under $d$ are independent by the forward assertion, so they form a basis of $k_l$ by dimension. Divide $D$ by a product of these units with matching image. The quotient is totally positive by the forward assertion, so the product has trivial signature and hence trivial image.

Consequently two dyadic units with identical signs and even valuations at all odd places have identical images. If their odd valuations are even except possibly at the unique prime above 3, apply this statement to the ratio of each element to any of its conjugates. Then the two images differ by a constant in $\mathbb F_2$, since their sum is fixed by Frobenius.

## 2. The lower level permits just four prefix patterns

Write $m=3^a$, $M=m/3$, $N=mq$. Suppose no witness occurs at the chosen index. Put
$$
 A=P^2-2Q\mp Q\xi_N,
$$
with minus at $N$ and plus at $2N$, using the same notation for the real field of conductor $N$. The root ratio has infinite order since $P^2/Q$ is nonintegral. As in [the comparison proof](compression.md#arithmetic-inputs), all odd valuations of $A$ are even. Indeed the index prime $q$ would require $m\mid q\pm1$ and 3 would require $q\mid 3\pm1$. At other odd primes dividing the norm, the reduced root ratio has exact order $n$, so these are first divisors outside the discriminant. Their valuations in the norm agree with those in $U_n$. The equation $A=0$ prescribes the residue of the integral generator $\xi_N$ uniquely, giving only one degree-one place per such prime. Thus the odd valuations of both $A_l=N_{K_N/K_l} A$ are even, for $l=m,M$.

We have $A\equiv1+2\xi_N\bmod4$. Therefore
$$
 A_m\equiv1+2\sigma_{1/q}\xi_m,\qquad A_M\equiv1\pmod4.
$$
For the first relative trace sum the $q$ lifts of 1 modulo $m$ and omit the multiple of $q$, giving $-\sigma_{1/q}\xi_m$. For the second remove a repeated 3, so all three lifts participate and the trace vanishes. The sign principle makes $A_M$ totally positive.

For a cutoff $0\le r<l/2$ write $I_l(r)$ for the prefix indicator on opposite unit pairs modulo $l$, using representatives $1\le j<l/2$. On sign vectors let $(\sigma_t I)(j)=I(tj)$. The sign vector of $A_l$, with negatives marked, is
$$
 I_l(r_l)+\sigma_{1/q}I_l(s_l),
$$
where $r_l,s_l$ come from one cutoff $K<N/2$ by reducing $K,\lfloor K/q\rfloor$ modulo $l$ and folding a residue $u$ to $\min(u,l-1-u)$. Indeed the signs at $N$ are the prefix through $K$ up to complementation, which disappears as the relative degree is even. Count positions in opposite residue classes, then remove multiples of $q$. Each complete period contributes twice and a remainder folds by reflection.

At $M$ these prefixes are translates. They have the same size, so they coincide and are invariant under $q$. The order of $q$ modulo sign is a nontrivial power of three by assumption. Its subgroup contains the kernel of reduction to $M/3$, of order three. No proper nonempty prefix is invariant. A prefix containing 1 contains the entire fiber over 1 and hence passes $M/3$. Since every fiber has a representative below $M/3$, it then contains every fiber.

Consequently the lower prefixes are both empty or both full. The integer cutoff at an empty prefix is 0, and at a full prefix it is $(M-1)/2$ since this last position is a unit. Lifting the two cutoffs to $m$ gives the possibilities below, with the boundary $M$ itself a nonunit.

| At $M$ | Possible prefixes at $m$ |
|---|---|
| Empty | Empty or $j<m/3$ |
| Full | Full or $j<m/6$ |

## 3. The obstruction in a cubic field extension

Write $x=\bar\xi_m$ in $k_m$, $z=\bar\xi_M=x^3+x$ in $k_M$, $w=1/(1+x)$. Put $E=1+\xi_m$. Its odd valuations away from 3 vanish since $E$ is a root of unity times $(1-\zeta_m^3)/(1-\zeta_m)$. Its sign marks $j>m/3$. The prefix $j<m/3$ is the signature of $-E$, and $j<m/6$ that of $-E\sigma_2 E$, by checking the three subintervals. Direct substitution gives $d(E)=w$.

Hence, up to a constant in $\mathbb F_2$, the first row of the table gives residues $0,w$ and the second $0,w+w^2$. Apply the final form of the sign principle to $A_m$ and the product realizing its signature. Conjugating by $q$ yields
$$
 x^2=\epsilon V+\epsilon'\sigma_q V+c,\qquad
 V=w\text{ or } w+w^2,\quad \epsilon,\epsilon',c\in\mathbb F_2 .
$$
For the relative trace $T:k_m\to k_M$ the polynomial of $x$ is $X^3+X+z$, and that of $w$ is $X^3+(X+1)/z$. Indeed $x$ generates the residue extension and substitution gives the second equation. Thus $T(x)=T(w)=0$ and tracing forces $c=0$. In particular both coefficients cannot vanish.


Write $\operatorname{tr}$ for absolute trace on either field. We have $\operatorname{tr}(z)=0$ and $\operatorname{tr}(1/z)=1$. Indeed $M\ge9$, so the first relative trace of $z$ vanishes. Taking reciprocals in the cubic equation shows that the relative trace of each reciprocal is the next reciprocal down, ending at $\bar\xi_3=1$.

The same cubic equations give
$$
 \operatorname{tr}(x^6)=\operatorname{tr}(x^3)=\operatorname{tr}(z)=0,\qquad
 \operatorname{tr}(w^3)=\operatorname{tr}(1/z)=1,\qquad
 \operatorname{tr}((w+w^2)^3)=\operatorname{tr}(w^5)=\operatorname{tr}(1/z^2)=1.
$$
In the last step the $w^3,w^6$ traces cancel, $T(w^4)=0$ and $T(w^5)=T(w^3+w^2)/z$. Thus neither kind of $V$ can supply $x^2$ alone, even after conjugation. We must have $x^2+V=\sigma_q V$.

**The sixth prefix.** For $V=w+w^2$ use
$$
 T(wx)=T(wx^2)=1,\quad T(w^2 x)=0,\quad x^4=x^2+zx .
$$
These follow from $wx=1+w$ and the cubic equation. Consequently
$$
 T(V^2 x^2+V x^4)=1+z.
$$
Its absolute trace downstairs is 1, since $k_M$ has odd degree. Expanding the cube therefore gives $\operatorname{tr}((x^2+V)^3)=0$, contradicting conjugacy.

**The third prefix.** Let $s_2$ and $s_3$ be the pair sum and product of the three relative conjugates. For $w$ both equal $1/z$, and conjugating preserves their equality. But
$$
 s_2(x^2+w)=1+1/z+T(x^2w)=1/z,\qquad
 s_3(x^2+w)=(z^3+z^2+1)/z.
$$
For the product, use $x^2+w=(x^2+x+z+1)/(1+x)$. The numerator has norm $z^3+z^2+1$ by the cubic equation, or by taking the determinant of multiplication in the basis $1,x,x^2$. The denominator has norm $z$. Since $z\ne0,1$, the two values differ. This final contradiction proves the claim.

## Checks and limits

The [independent finite check](audit_cube_trace.py) directly compares the two prefix sums at $m=27,81,243$ with the inverse formula. It also checks the cubic computations in binary polynomial arithmetic. The proof applies without an upper bound on $a$ or $q$. The classes $q\equiv\pm1\bmod3^{a-1}$ require another argument. At $m=27$ the top sign equation alone admits a collision at the excluded class $q\equiv-8\bmod27$. This is a collision of signs, not a Lucas counterexample.

The claim uses [the sign basis](../interval/odd.md) and the arithmetic reduction above. It has no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and exposition.
