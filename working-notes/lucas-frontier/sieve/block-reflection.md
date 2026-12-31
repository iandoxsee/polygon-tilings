# A reflection on a whole block of index primes

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively. This uses the written [mixed-digit theorem](mixed-digit.md), including its argument with modular functions. The sign test enters the Lucas problem under the [coefficient and index hypotheses](peeling.md). The new Lean checks below cover parts of the algebra.

## 1. Two infinite sets of primes

Take any even $P$ coprime to 3 with $P^2>12$, and take $Q=3$. In $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$, a witness means a prime outside $P^2-4Q$ which divides $U_n$ to odd order and divides no earlier positive-index term. Consider two sets of primes.

| Set | Membership | First examples |
|---|---|---|
| A | $p\equiv17\bmod32$, 3 nonsquare modulo $p$, and $18$ an eighth power modulo $p$ | 17, 1361, 2417, 4337 |
| B | $r\equiv3\bmod4$ | 3, 7, 11, 19, 23 |

**Claim.** Every index formed using at least one prime from each set, no other odd primes, and any power of two, has a witness. Choose as many distinct primes from each set as desired. Every positive exponent on each selected prime works. For example the odd part may be $17^i1361^j7^k19^l$ for any $i,j,k,l\ge1$. The same conclusion holds in rows A and B of [the table](peeling.md) with $D=3$ and in its fourth row with $D=3$.

The sets have respective prime densities $1/128$ and $1/2$ by §5. In particular there is no cutoff on the size of the primes. The result gives no conclusion for an index made solely from one of the two sets. This is still short of the eventual assertion for all indices in [Granville, §7](https://arxiv.org/abs/1212.6306).

![A block of primes acting together, with examples from both sets](block-reflection.svg)

A [separate boundary argument](reflection-boundary.md) also allows 97 together with any two or more distinct odd primes all different from 1 modulo 8. A [graph criterion](tree_extension.md) gives a different construction, illustrated in the second panel above.

## 2. Negating just part of the coordinates changes a sign

Write $K=AB$ with $A,B>1$ odd, coprime and squarefree. Here $A,B$ denote the products of the selected primes. For now there are **no congruence conditions** on them. Let $s$ be $-1$ on $A$ and $+1$ on $B$. With $j$ defined in [Mixed digits, §2](mixed-digit.md), write $f(t)=j(t,1)$ on all residues, including nonunits. Then
$$
                          f(st)\ne f(t)\quad\text{for some }t.
$$
This extends the [one-coordinate proof](local-reflection.md). In particular the stabilizer of $f$ contains no square root of one other than global signs.

**Proof.** Assume equality throughout. On the product of projective lines write $F(x,z)$ for $j(c,e)$, using the ratio $c/e$ in each prime coordinate. The variables $x,z$ collect the coordinates on $A,B$ respectively. Write $J$ for the sum of $j$ and its swap. The factor move in [Mixed digits, §2](mixed-digit.md) transfers the assumed symmetry to all projective points. In fact a coordinate at infinity becomes zero and all other coordinates are scaled as specified by the primes moved, commuting with $s$. Thus
$$
 F(-x,z)=F(x,z),\qquad J(x,z)=F(x,z)+F(2x,2z).
$$
Projective transformations below act independently in each slot, including at zero and infinity. Put $\tau z=z/(1+z)$. The four-term identity says
$$
 J(x,1+z)=F(x-1,z)+F(1-1/x,\tau z).
$$
Adding this identity at $x$ and $-x$ gives
$$
 V_x(z)=V_{1/x}(\tau z),\qquad V_x(z)=F(x-1,z)+F(x+1,z).
$$
This is valid even for a tuple mixing zero, infinity and ordinary entries. Repeating it makes $V_x$ invariant under $\tau^2$, hence under $\tau$ since its order $B$ is odd.

Translation by two fixes the infinite slots and visits every choice of finite entries in the other slots by CRT. Sum the preceding differences along this orbit. Whenever $a,b$ have the same infinity slots, $F(a,z)+F(b,z)$ is invariant under $\tau$. So is $J(a,z)+J(b,z)$, since scaling by 2 normalizes the lower shears.

For affine $a,b$ with the same zero slots, the inverse tuples have the same infinity slots. Since $J(a,z)=J(1/a,1/z)$, the difference $J(a,z)+J(b,z)$ is invariant under the conjugate upper shear as well. These two shears act transitively on the product on $B$. Indeed their powers isolate each prime by CRT, translations connect the finite points, and the lower shear connects infinity to a finite point. The difference is therefore constant in $z$.

It remains to compare *different* zero patterns. For any affine $a$, replace each zero in $a$ by infinity and keep the nonzero entries fixed, giving $a'$. By the infinity sum rule of [Mixed digits, §2](mixed-digit.md), $J(a',z)$ is the sum over all finite assignments in those slots. Modulo functions constant in $z$, each pattern with a nonzero assigned entry occurs evenly, because that entry has $p-1$ choices. Only the all-zero assignment remains. Thus $J(a',z)+J(a,z)$ is constant in $z$. The same reasoning applies to $1/a$, as its finite nonzero entries are simply inverted. It follows that $J(a,z)+J(a,1/z)$ is constant in $z$.

Now $J(a,z)+J(1,z)$ is invariant under the lower shear and changes only by a constant under inversion, hence is invariant under the upper shear too. It is constant. On the affine chart $J$ is a sum of a function of $a$ and a function of $z$. This contradicts [Mixed digits, equation (1)](mixed-digit.md), since both blocks are nonempty and taking differences in every prime coordinate kills each summand. This proves the reflection claim.

## 3. When several multipliers detect a reflection

For a unit $t$ write $\delta_t f(x)=f(tx)+f(x)$ in characteristic two. Let $L$ be a list of units of $K$. Suppose a unit $g$ has $g^{2^d}=s$. For each $t\in L$ suppose some power of $t$ equals $g^{2^{e_t}}$ with $e_t\ge0$. Then
$$
     1+\sum_{t\in L}2^{e_t}\le2^d
     \quad\Longrightarrow\quad
     \prod_{t\in L}\delta_t T_K(x,u)\ne0\quad\text{for some }x,u.
$$

Indeed $T_K(2x,u)=f(ux)+f(x)$ by the [quarter comparison](../even/all-odd.md#2-convert-a-to-a-relation-on-pairs), including the zero input. Use an odd positive lift of $g$ for $u$. In the commutative binary group algebra, $\delta_t$ divides $\delta_g^{2^{e_t}}$ by the geometric sum and Frobenius. Identical vanishing would force $\delta_g^{2^d}f=\delta_sf=0$, contradicting §2. [BlockBudget.lean](BlockBudget.lean) verifies this algebra given the power relations and the final nonvanishing.

For $m$ with radical $K$ substitute $x=(m/K)y$ in the test at $m$. The odd interval multiplier reduces by reflection to the same quarter and the unit restrictions are unchanged. See [the descent formula](common-quarter.md#5-removing-the-test-on-multiples-of-d). Thus no exponent bound enters. Take $L$ to consist of 2 and the missing primes of $D$.

## 4. Why the example works

Use the part of the unit group of power-of-two order, obtained by projecting away odd-order factors. This projection of any unit is a power of it, by CRT on the two parts of its order. On $A$ let $g$ equal the projection of 3, and on $B$ let $g=1$. Since 3 is nonsquare and $16\parallel p-1$ at each prime of $A$, every local order of $g$ there is 16, so $g^8=s$.

The projections of 2 and 3 on $B$ have order at most two when defined, because $r\equiv3\bmod4$. Thus the projection of $3^2$ equals $g^2$ if 3 is a unit. On $A$ the projection of $18=2\cdot3^2$ has order at most two by the eighth-power condition. Squaring gives that the projection of $2^2$ on $A$ is $g^{-4}$. On $B$ the projection of $2^2$ is trivial, so $g^4$ is a power of 2. We can omit 3 from $L$ if it divides $B$. In all cases the cost is at most
$$
                    1+4+2=7\le8 .
$$
This proves §1. No relation between different primes of $A$ via quadratic reciprocity is needed.

## 5. General coefficients and densities

More generally fix $D$ as in [the coefficient table](peeling.md). Let $T$ be its set of prime divisors. Choose $b\ge4$ with
$$
             1+4+2|T|\le2^{b-1}.
$$
A prime belongs to the first set if $2^b\parallel p-1$, $p\nmid D$, and in a cyclic quotient of order $2^{b-1}$ of the local units there is a choice of generator in which 2 has exponent $-2$ and every $\ell\in T$ has exponent 1. Keep the second set unchanged. When $T=\{3\}, b=4$, these are exactly §1's conditions. Lifting a generator to the group of order $2^b$ introduces at most a sign, removed by squaring. Use the chosen lifts on the first set and the identity on the second. This gives $g^{2^{b-1}}=s$, a cost of 4 for 2 and 2 for each missing prime. The conclusion holds for every mixed selection in the domain of the relevant row, including the restriction $4\mid n$ in row C.

For completeness assume $T\ne\varnothing$. Put $h=2^{b-1}$. The first set has prime density
$$
               2^{-b}h^{-|T|}.
$$
Indeed $p\equiv1+2^b\bmod2^{b+1}$ has density $2^{-b}$. Over $\mathbb Q(\zeta_{4h})$ adjoin the $h$th roots of 2 and the primes in $T$. As in the [Kummer degree argument](../interval/coverage.md#2-why-the-independent-variables-are-valid), the degree is $(h/2)h^{|T|}$. The radical of 2 gives degree $h/2$ because the base contains $\sqrt2$ and cannot contain the nonnormal field generated by the fourth root. Each odd radical gives degree $h$ by Eisenstein at a prime unramified in the preceding extensions. In the lifts of the prescribed cyclotomic automorphism, the Kummer exponents run over all even classes at 2 and independently all classes at the odd primes. Reduction at a prime above $p$ identifies these with exponents in the quotient via $u\mapsto u^{(p-1)/h}$. Exactly $h/2$ vectors qualify, the odd multiples of $(-2,1,\ldots,1)$. This condition is conjugacy invariant, since the chosen automorphism fixes the $h$th roots of unity and a change of primitive root scales all exponents together. Chebotarev gives the formula. This counts individual primes. It is not a density estimate for unrestricted indices.

## Verification boundary

[MixedDigit.lean](MixedDigit.lean) proves a finite implication inside the earlier mixed-digit theorem. Given the pointwise identities, a vanishing mixed difference at one prescribed nonzero step per affine coordinate forces vanishing on all projective rectangles for $j$. It does not prove the analytic contradiction, the centered-sum identities, or the new block argument. See [Lean output](graph-lean.txt) and [finite checks](audit_blocks.py).

The finite checker uses direct floors on 1,710 splits up to complement through $K=4000$, including 48 where both blocks contain at least two primes. It checks the joint test at four sample indices and verifies the new-prime property on 24 recurrence terms for $(4,3),(2,-3),(10,3)$ by removing factors shared with the discriminant or any $U_{n/p}$ and testing the remainder for squareness. The largest sample index is 485,877. The checker and [one-coordinate audit](audit_reflection.py) require Python 3 with assertions enabled. To reproduce [the Lean output](graph-lean.txt), use the [Lean project](../../lean/) and run lake env lean -DwarningAsError=true on MixedDigit.lean, BlockBudget.lean and [ChainCoefficient.lean](ChainCoefficient.lean).

**Why the extra difference in §3 matters.** At $K=15$ take $s=4$, which changes one sign. Directly $f(4t)+f(t)=1$ on the units and 0 elsewhere, by summing the two positions 4 and 7 in $T_{15}(2t,19)$. This is nonzero, yet constant on each gcd class. Taking a further unit difference always gives zero. Thus the stronger assertion that $\delta_s T_K$ itself is always nonzero would be false, as the [earlier example](../interval/README.md#the-exception-is-real) illustrates. This is a limitation of the sign criterion.
