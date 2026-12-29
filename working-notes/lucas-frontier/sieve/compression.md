# Testing a factored Lucas index without building it

**Proposed certificate theorem.** Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$. Write $U_0=0$, $U_1=1$, $U_{n+2}=PU_{n+1}-QU_n$. A witness is a prime away from $P^2-4Q$ that divides $U_n$ to odd exponent and divides no earlier positive-index term.

Take **any** $N\ge3$ odd or divisible by four. The input to [check](compress.py) is the prime factorization of $N$ and an integer test bound $R\ge3$. If it returns True, there is a witness at $N$ and, when $N$ is odd, also at $2N$. False is inconclusive. The criterion is uniform in the coefficients, primes and exponents. We do not know that some bound always works.

The [applications](products.md) include a family with arbitrarily many prime factors, all exponents free, and examples with a possible old prime.

**What makes this possible?** As the cutoff moves, a test of slope $r$ crosses fewer than $r$ integer heights. Between crossings we need only the parity of the number of allowed positions. An old prime used to force us to compare two very large slopes. Instead test at the same small slope on two levels. The old prime cancels, and both levels use the same parity.

![Two levels share a parity bit](compression.svg)

## 1. The sign equations

Let $q$ be the largest prime of $N$ and $d=N/q^{v_q(N)}$. Use any positive odd tests $r$ prime to $N$. Take parities throughout. For $M\mid V$ define

$$
 F(V,M,k;r)=\sum_{\substack{1\le j\le k\\(j,M)=1}}\lfloor rj/V\rfloor,\qquad
 J(V,M;r)=\sum_{w\mid\operatorname{rad}M} h_{V/w}(r).
$$

Here $h_1=0$, and for $v>1$ put

$$
 h_v(r)=[2(r^{-1}\bmod v)>v]+[v=2](r-1)/2 .
$$

If a witness is absent, one integer $0\le k<N/2$ works for all tests.

* **Single level.** If $d>1$ and $d$ divides neither $q-1$ nor $q+1$, or $N$ is a power of two, take $M=N$. Then $F(N,N,k;r)=J(N,N;r)$.
* **Odd prime power.** Again $M=N$. Add to the right side either zero for every test or the Legendre bit of $r$ modulo $q$ for every test.
* **Paired levels.** In the remaining case $d>1$ and $d\mid q\pm1$, take $M=N/q$ and $y=k\bmod M$. Then

$$
 F(N,M,k;r)+F(M,M,y;r)=J(N,M;r). \tag{1}
$$

For example, $N=5^2\cdot101$ gives $M=25$. Here 101 can occur in the top cyclotomic factor as an old prime since $25\mid100$. We can still use slopes 3 and 7 without computing a symbol in the residue field at 101.

### Arithmetic inputs

Use the [comparison proof](comparison.md), §§1–3, with its multiplier bound replaced by the following order argument. At an index prime $\ell$ dividing the norm the reduced root ratio has order $n/\ell^{v_\ell(n)}$ dividing $\ell\pm1$. Two is excluded by $Q$ even. If $\ell<q$ is odd, $q$ cannot divide either neighbor of $\ell$. This leaves only $q$, and only if $d\mid q\pm1$. Away from the index, the order gives primitivity and the unique degree-one place over each norm prime gives even ideal valuation under failure. These steps use the identical element $B$ and reference $R_N=5-2\xi_N$ of that proof, with $\xi_t=\zeta_t+\zeta_t^{-1}$. The root ratio has infinite order since $P^2/Q$ is not an integer.

For the test unit $E_r(\zeta_N)$ of the comparison proof, the reference contribution is $J(N,N;r)$. Expand $\Phi_N(2)$ by Möbius inversion and use the [Lenstra–Granville inverse formula](seven.md#an-existing-inverse-formula). The factor $2^{(1-r)/2}$ contributes only at $v=2$, since $2^v-1\equiv7\bmod8$ for $v\ge3$. The real signs give a prefix or a suffix. For a suffix, $N$ is odd. The full bit is zero for two or more distinct primes by the Chinese remainder permutation argument in §4 there. For an odd prime power it is the Legendre bit by cyclicity. At that prime the unit reduces to $r$, so its possible finite contribution also just toggles that bit. This gives the first two cases.

### Why the paired equation holds

Use the product of $E_r(\zeta_N)$ and $E_r(\zeta_N^q)$, the second unit coming from $K_M=\mathbb Q(\xi_M)$. At a place above $q$, the second reduction is the $q$th power of the first, by Frobenius. Their product is a square. This removes the old prime completely.

To find the extra reference contribution, take the relative norm of $R_N$ to $K_M$. Modulo four it is $1-2\operatorname{Tr}_{K_N/K_M}(\xi_N)$. The lifts of 1 modulo $M$ are $1+iM$ for $0\le i<q$. They parametrize the relative embeddings after omitting nonunits, since $M>2$ separates the two signs. The full geometric sum vanishes. If $q\mid M$ no lift is omitted, so the norm is 1 modulo four. Otherwise one lift is omitted and the trace is $-\xi_M$ since $q^{-1}\equiv\pm1\bmod M$. The norm is then $R_M$ modulo four.

Indeed the projection formula for local Hilbert symbols pairs the relative norm with the lower unit. Equivalently take the product of odd local symbols above each lower prime. Quadratic characters of a lower unit are raised to the residue degrees, exactly the weights in the valuation of the ideal norm. The relative norm and either comparison element are totally positive. Their quotient is 1 modulo four at two, hence has trivial symbol against units there by the unramified argument in [§2](comparison.md#2-choose-a-reference-to-handle-two). Reciprocity therefore identifies their odd contributions. The extra bit is zero for $q\mid M$ and $J(M,M;r)$ otherwise. In the latter case adding this cancels the terms indexed by multiples of $q$ in $J(N,N;r)$. Both cases give $J(N,M;r)$.

At embedding $j$ the extra sign is

$$
 \lfloor rj/M\rfloor+\lfloor j/M\rfloor .
$$

The second floor comes from the sine denominator. It makes the sum periodic in $j$ modulo $M$ because $r$ is odd. For a suffix the extra full bit vanishes. If $q\nmid M$ the relative degree $q-1$ is even. If $q\mid M$ then $M$ still has two distinct primes and the lower full bit vanishes. Thus we can work with a prefix.

When $q\nmid M$, restore positions $j=qt\le k$ with $(t,M)=1$. The first bit there is $\lfloor rt/M\rfloor$. The extra sign equals the same bit since $q\equiv\pm1\bmod M$, $t<M/2$ and the sine quotient is even under reflection of its argument. Their sum vanishes. When $q\mid M$ no restoration is needed. The common filter is now $(j,M)=1$. Over a complete period the extra sign sums to zero by pairing $j$ and $M-j$. On the last partial period the denominator floor disappears after translation. This proves (1).

## 2. Sweep the heights

For $0\le K<V$ let $A_M(K)$ count positive integers at most $K$ coprime to $M$, and put $e=A_M(K)\bmod2$. Count by horizontal lines at height $i$. For $1\le i\le\lfloor rK/V\rfloor<r$, the positions contributing at that height are precisely the allowed $j$ with $iV/r<j\le K$. Equality at the left is impossible since $(r,V)=1$. Thus

$$
 F(V,M,K;r)=
 \sum_{i=1}^{\lfloor rK/V\rfloor}
 \left(e+\sum_{w\mid\operatorname{rad}M}\left\lfloor\frac{i(V/w)}r\right\rfloor\right)\pmod2 . \tag{2}
$$

The inner sum counts the allowed positions up to $iV/r$ by inclusion-exclusion. In (1) the two parities coincide because $k-y$ is a multiple of $M$ and $\varphi(M)$ is even.

For each possible $e$, start with the all-zero vector of test bits. Sweep $K/V$ from zero to $1/2$ for the top level, and to 1 for the lower level, excluding the right endpoint. At each fraction $i/r$, toggle the corresponding coordinate by the parenthesis in (2). Group equal fractions before saving the next vector. This allows even unrealizable combinations of parity and interval, which can only add survivors.

In the paired case look for a vector from each list, with the same $e$, whose bitwise sum equals the reference vector. A set lookup suffices for the second list. In the single case look for the target itself, also admitting the Legendre adjustment when specified. If all lookups fail, the necessary equation is impossible.

## 3. Remove dependence on the size of the index

For each $r$ keep the residues $V/w\bmod 2r$ occurring an odd number of times. Start with the singleton $V/\operatorname{rad}M$ reduced modulo $2r$ by modular powers. For each prime $p\mid M$ add the current list to its multiple by $p$, cancelling duplicate entries in pairs. This implements the two choices in forming each divisor. For $p=2$ cancel duplicates even within the multiple list since doubling need not be injective. At most $2r$ entries are stored.

These residues suffice for (2). For $v>1$ and $r>1$ the inverse bit in $h_v$ is $[2(-v^{-1}\bmod r)>r]$ since the positive inverse is $(1+v(-v^{-1}\bmod r))/r$. The boundary for $v=2$ gives equality on the lower side. Toggle once if the actual term $v=1$ occurs, since the residue rule would give 1. Add the power-of-two correction if the actual term $v=2$ occurs. These cases are recognized from the factorization since $N$ is odd or divisible by four and the minimum $N/\operatorname{rad}M$ is respectively 1 or 2.

For tests up to $R$, the number of rational crossings is $O(R^2)$. The elementary implementation takes $O(R^3+\omega(N)R^2)$ small arithmetic operations plus modular powering, sorting and set operations. Here $\omega(N)$ counts distinct primes. Test vectors use $O(R)$ bits each. For fixed $R$ the cost is polynomial in the **factored input length**, including binary exponents. This does not include factoring or proving primality. The routines for whole families in [products.md](products.md) can require far more states.

### Why no fixed list can finish this argument

Given any finite list of odd integer tests choose a prime $p>5$ congruent to 1 modulo twice their least common multiple, by Dirichlet's theorem. At $N=5^2p^2$ both primes repeat. For tests coprime to $N$ the step for $p$ cancels every residue, the target is zero and the empty prefix passes. This defeats any fixed list in this criterion. It says nothing about the actual Lucas cutoff or other choices of units. For [one example](large.txt) extending the test bound from 41 to 115 suffices.

## 4. Checks and use

~~~python
from compress import check
print(check({5: 2, 101: 1}, 29))   # True for N = 2525
~~~

[Compress.lean](Compress.lean) proves the horizontal count for arbitrary finite filters, the parity identity and the order-three cancellation used [next](products.md). See [axioms](compress-lean.txt). It does not formalize the Hilbert symbols, program or resulting Lucas theorem.

[audit_compress.py](audit_compress.py) checks the residues, reference and sweep directly for every admissible $N$ from 4 through 600. It also checks the paired equation **before assuming failure** by retaining the Jacobi symbol of the product unit modulo the absolute Lucas cyclotomic norm. This uses all eligible $12\le n\le350$ and five coefficient pairs, skipping unit norms. The 62,700 comparisons include 2,708 with $q$ dividing the norm. The denominator sign is essential, already at $P=-1,Q=6,n=12,r=1$. See the [log](audit_compress.txt) and [reproduction commands](products.md#reproduction).

This is a research draft for independent review concerning [Granville, §7](https://arxiv.org/abs/1212.6306). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, implementation and writing.
