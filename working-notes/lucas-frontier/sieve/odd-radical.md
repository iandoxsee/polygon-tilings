# Arbitrary exponents with the odd radical at most 10,000

**Computer-assisted proof draft for independent review.** Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$. Write
$$
 U_0=0,\qquad U_1=1,\qquad U_{i+2}=PU_{i+1}-QU_i,\qquad \Delta=P^2-4Q.
$$
A witness at $n$ is a prime outside $\Delta$ dividing $U_n$ to odd order and dividing no $U_j$ with $0<j<n$.

**Claim.** There is a witness at every $n>30$ with
$$
 m=\prod_{\substack{p\mid n\\p\text{ odd prime}}}p\le10000 .
$$

The product counts each odd prime just once. For example, this includes $2^a3^b5^c11^d53^e$ for all nonnegative exponents giving $n>30$, since $3\cdot5\cdot11\cdot53=8745$. The threshold 30 cannot be lowered since at $P=1,Q=2$ the term $U_{30}=-5^2\cdot11\cdot89$ has no witness. The three primes occur at 6, 10 and 15.

**Idea.** The exponents can grow indefinitely. To remove them, first test the signs at the smaller conductor $m$. In one case this forces the last block to end at its boundary or its middle. Reflecting the positions contributing to each floor sum then removes its unknown starting position. We only need to test sums of two residues modulo $m$. In the remaining case the largest prime can contribute an extra sign, which we read at that prime alone.

![Two units whose labels disagree at an end and at the middle for index 45.](odd-radical.svg)

## 1. Arithmetic reduction

The following cases are covered by earlier results.

* Real roots are covered by [Granville, Theorem 3](https://arxiv.org/abs/1212.6306).
* For at most one odd prime use the [prime and power-of-two synthesis](binary-prime.md). For $4\mid n$ use the [even reflection proof](mixed-reflection.md).
* For squarefree indices use the [squarefree argument](squarefree-complete.md).

We therefore assume $\Delta<0$, $n=N$ or $2N$, $N=ms$ odd, $m$ squarefree with at least two primes and $s>1$ supported on those primes. In particular $s\ge3$. Put $q=\max\{p:p\mid m,\ p\text{ prime}\}$.

Suppose there is no witness. Write $\alpha,\beta$ for the characteristic roots and $C_n=\Phi_n(\alpha,\beta)$ for the homogeneous cyclotomic factor. We use the [arithmetic comparison](comparison.md) with the [order argument for arbitrary support](compression.md#arithmetic-inputs). Here is the reduction with the relevant hypotheses.

* The ratio $\alpha/\beta$ has infinite order since otherwise $P^2/Q$ would be an integer. Two never divides $U_n$. At each prime $\ell\mid C_n$ the reduced ratio has order $n/\ell^{v_\ell(n)}$, dividing $\ell-1$ or $\ell+1$. If $\ell\nmid n$ this gives first appearance outside $\Delta$ with unchanged valuation in $U_n$. Among index primes only $q$ can divide $C_n$, since no smaller odd prime has a neighbor divisible by $q$.
* The element $P^2-2Q\mp Q(\zeta_N+\zeta_N^{-1})$ of the real cyclotomic field has norm $C_n$, with minus for $N$, plus for $2N$. Its vanishing determines the residue of the integral generator uniquely in the prime field. Thus the ideal valuation at that unique place equals the valuation of the norm. All valuations are even except possibly one over $q$.
* We have $C_n=\Phi_m(\alpha^s,\pm\beta^s)\equiv1\bmod8$, with plus for $N$, minus for $2N$. At two, the roots lift separately from 0 and 1. The even root raised to $s$ vanishes modulo eight and the odd root has even exponent in the remaining term.

Consequently either $C_n=z^2$ or $C_n=\epsilon q z^2$ with $\epsilon=\pm1$. Use §§2–3 for the first case, §4 for the second.

In both cases there is one cutoff $0\le k<N/2$. The real embeddings where the displayed element is negative form a prefix of unit positions through $k$ at $N$ and its complement at $2N$, by monotonicity of the cosine. Throughout, a prime on a sum means $(j,m)=1$ and sign equations are modulo two. For $v=m,q$ and positive odd $r$ prime to $v$, set
$$
 S_v(j;r)=\lfloor rj/v\rfloor+\lfloor j/v\rfloor.
$$
This is the sign of the unit $E_r(\zeta_v)=\zeta_v^{(1-r)/2}(1-\zeta_v^r)/(1-\zeta_v)$ at position $j$, written as a bit. It is periodic modulo $v$ and even under negation.

The [reference comparison](compression.md#why-the-paired-equation-holds) uses a relative norm. The relative norm of the reference $5-2(\zeta_N+\zeta_N^{-1})$ to conductor $v$ is 1 modulo four. Indeed removing one repeated prime above $m$ gives trace zero for the root sum, since all lifts are units and form a complete geometric sum. This uses only $s>1$. Thus by the [lower comparison](windows.md#1-what-a-missing-witness-would-imply) the sign sum through $k$ equals just the contribution of any odd valuation. A suffix gives the same equation. At $m$ the full bit vanishes by the [permutation sign](comparison.md#4-replace-a-suffix-by-a-prefix) since $m$ has at least two primes, and at $q$ the relative degree is even.

## 2. A square leaves only ends and the middle

Assume $C_n=z^2$. If $m\mid s$ the [four-direction argument](squareful.md) already excludes a signed square. Thus $1<\gcd(s,m)<m$.

The sign product is positive, and $\varphi(N)/2$ is even, so the prefix contains an even number of units. The lower comparison gives
$$
 \sum_{1\le j\le k}' S_m(j;r)=0.
$$
Complete blocks cancel by reflection. Put $c=k\bmod m$. Reflect the last block as necessary to obtain a prefix through $\min(c,m-1-c)$ with an even number of units.

**First check.** In the ordered list of units below $m/2$, every nonempty proper prefix of even length has odd $\sum\lfloor rj/m\rfloor$ for some positive odd $r$ prime to $m$. The certificate checks this by eliminating lengths as it scans successive multipliers.

Hence the folded prefix is empty or full. Since both 1 and $(m-1)/2$ are units, we have
$$
 k\equiv 0,-1\quad\text{or}\quad (m-1)/2 \pmod m.
$$
For a residue $-1$ increase the cutoff by one nonunit. The first two cases are now an end, the last a midpoint.

## 3. Reflected slopes rule out both

For an integer $t$, let $F(t)$ count the positive integers through $2(t\bmod m)$ prime to $m$, modulo two. Write
$$
 H_v(t)=[2(t\bmod v)>v],\qquad F(t)=\sum_{d\mid m} H_d(t),\qquad G(t)=F(t)+F(t/2).
$$
Division by two here is modular. The formula for $F$ follows by inclusion-exclusion since $\lfloor 2t/d\rfloor\equiv H_d(t)\bmod2$ and $m$ is squarefree.

**Second check.** For every residue $s\bmod m$ with $1<\gcd(s,m)<m$, both of the following pairs exist, possibly different. In each row $x,y$ are units modulo $m$ and $x+y\equiv s\bmod m$.
$$
 \begin{array}{ll}
 \text{end} & F(x^{-1})\ne F(y^{-1}),\\
 \text{midpoint} & G(x^{-1})\ne G(y^{-1}).
 \end{array}
$$
For example at $N=45$ take $x=1,y=2$. Their inverses are 1 and 8 modulo 15. The end bits are 0 and 1, the midpoint bits 1 and 0.

To see the contradiction, choose positive even $a=-x^{-1}$ and $b=-y^{-1}$ modulo $m$. Put $r=1+as$, $r'=1+bs$. They are inverse modulo $N$ since $a+b+abs\equiv0\bmod m$. At this upper level, the [single-level comparison](squareful.md#1-two-scales-of-one-cutoff) yields
$$
 \sum_{1\le j\le k}'\lfloor rj/N\rfloor
 = \sum_{d\mid m} H_{sd}(r^{-1}). \tag{1}
$$
Indeed the comparison needs only that every valuation is even and that the least exponent $s$ in the reference is at least three. In particular it holds even if the order permits $q$ to return but its valuation is even.

At an end compare (1) at $r,r'$. At a midpoint compare the sum for $r,2r+N$ with the sum for $r',2r'+N$. The left sides agree by [reflection](reflected-grids.md#1-reflect-also-at-nonunit-parameters). Explicitly, expanding the floor at $r$ gives a base $\lfloor aj/m\rfloor$ and crossings at heights $i\ge1$ counting
$$
 is\le j\le k,\qquad j\equiv ix\bmod m.
$$
At an end the endpoints sum to $is$ modulo $m$, so reflection exchanges this class with $iy$ and preserves the unit condition. At a midpoint the doubled slope adds $j$ independently of $a$, and even heights cancel the first crossings. For each surviving odd $i$ the new endpoints are $(is+1)/2,k$ and the class is $ix/2$. The endpoints sum to $is/2$ modulo $m$, again giving the required reflection. The base sums agree by the lower comparison at $m$ with multipliers $a+m,b+m$ and, for the doubled slopes, $2a+m,2b+m$. Their additional floors are independent of $a,b$.

On the right, the least inverse at $sd$ is $1+s(b\bmod d)$, giving $H_d(b)$ since $s>2$. For $2r+N$ the modular half of this inverse lies above halfway just when the inverse is odd, giving $1+H_d(b/2)$. Summing over the even number of divisors of $m$ gives $F(b)$ at an end and $G(b)$ for the paired comparison at a midpoint. The other side uses $a$ instead. On units $F(-t)=1+F(t)$ since each divisor except 1 flips its bit. Thus $G(-t)=G(t)$, and both comparisons contradict the second check.

## 4. The returning prime

Suppose $C_n=\epsilon q z^2$. Then $q\equiv\epsilon\bmod8$. In fact
$$
 q\equiv\epsilon\pmod{8(m/q)} .
$$
To verify the sign here, reduce at each prime $\ell$ of $-\Delta$, which is odd and positive. The two roots coincide modulo $\ell$, giving $C_n\equiv(P/2)^{\varphi(n)}\not\equiv0\bmod\ell$ since $\Phi_n(1)=1$ and $(P,Q)=1$. Thus $q\nmid\Delta$ and quadratic reciprocity gives $(\ell/q)=(\epsilon q/\ell)=1$. Hence $(\Delta/q)=(-1/q)=\epsilon$. The order of the reduced root ratio therefore divides $q-\epsilon$ by Frobenius and is a multiple of $m/q$, as in [the return calculation](return-support.md#1-a-return-fixes-the-residue).

Apply the lower comparison of §1 at $v=q$. At the one place of odd valuation the root $\zeta_q$ reduces to 1, so the unit reduces to $r$. Consequently
$$
 \sum_{1\le j\le k}' S_q(j;r)=[(r/q)=-1] \tag{2}
$$
with Legendre symbol on the right. Only $(r,q)=1$ and oddness are needed. The summand including the unit filter is periodic modulo $m$ and even under reflection.

**Third check.** For every remaining $m,q$ satisfying the displayed congruence, no $0\le k\le(m-1)/2$ satisfies (2) for every odd $r$ in $1\le r<2q$ other than $q$. This suffices by the same block reduction as in §2 and finishes the proof.

## Finite checks and scope

Run either the [C++17 certificate](audit_odd_radical.cpp) or the [Python and NumPy implementation](check_odd_radical.py) with assertions enabled.

~~~sh
g++ -O3 -std=c++17 audit_odd_radical.cpp -o /tmp/odd-radical
/tmp/odd-radical
python3 -B check_odd_radical.py
~~~

Both check 2,827 odd squarefree composite radicals, 2,851,001 proper even prefix lengths, 3,134,190 shifts and 191 possible returns. The C++ version uses floors, direct counts of units and a table of squares. The Python version uses signs modulo twice the conductor, divisor sums for both labels and Euler's criterion. The order of testing multipliers affects only speed. Every excluded length, shift or cutoff has a witness in the finite computation. Both implementations avoid building $N$.

The bound 10,000 is only a verification limit. The three checks suffice at any odd squarefree composite $m$ for the cases $N,2N$ considered here. Removing the bound for all indices would also require addressing the [even tests](mixed-reflection.md). The proof depends on the cited drafts. The reflection identity at an end has a [Lean proof](MixedReflection.lean). Neither the complete argument nor these finite checks have an end-to-end Lean verification.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and exposition. No priority claim is made.
