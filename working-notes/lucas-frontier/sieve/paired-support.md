# A trace on the full support and a test for the square ratio

**Proof draft.** A prime in the conductor can make two branches of an elliptic curve collide after reduction. The unit used to test the collision becomes a square at just that place. This extends a [prime-conductor obstruction](paired.md) to a single calculation involving all the prime divisors at once. It takes one nonsymmetric row to rule out a square ratio. We give a separate criterion for a missing Lucas witness to force that ratio.

![A failed size cutoff at 329 and the first separating trace at k equal to eight.](paired-support.svg)

## 1. Statement

Let $N>30$ be **composite, squarefree and prime to six**. Write
$$
 K=\mathbb Q(\zeta_N)^+,\quad G=(\mathbb Z/N)^\times/\{\pm1\},\quad
 \eta_i=\zeta_N^i+\zeta_N^{-i},\quad \sigma=[2]\in G,\quad r=\operatorname{ord}(\sigma).
$$
Put $A=1/(1+\eta_1)$ modulo two. Let $\operatorname{Tr}$ denote the sum of the field traces of the factors of $\mathcal O_K/2$ to the binary field. Compute the following cyclic row of length $r$.
$$
 E_j=\operatorname{Tr}((A^2+A^3+A^4)\sigma^j A).
$$

**Ratio test.** If $E_j\ne E_{1-j}$ for some $j$, then for **every** rational $z$ with $v_2(z+1)=2$ the ratio
$$
 \frac{B_2}{B_1},\qquad B_i=\frac{z-\eta_i}{-1-\eta_i},
$$
is nonsquare in $K$. There is no splitting, sign or class number hypothesis here. Section 3 gives infinite families with unboundedly many prime factors.

**Lucas application.** Take $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$, with $P,Q$ odd coprime integers, distinct roots of nontorsion ratio, of either discriminant sign. Let $L$ be any positive integer supported on the primes dividing $N$. Use
$$
 n=NL\quad(Q\equiv5\bmod8),\qquad
 n=2NL\quad(Q\equiv7\bmod8).
$$
Assume the ratio test passes. For the following sufficient conditions let $q$ be the largest prime of $N$ and $M=N/q$.

1. The binary span of the negative sign vectors of $-1$ and the circular units $E_v(\zeta_f)$ from [polarization](polarization.md#1-the-statement), at all $f>1$ dividing $N$, contains $e_1+e_2$. These are the two coordinate vectors at the identity and doubling embeddings. The letter $E$ with an argument here denotes a unit, distinct from the trace row.
2. Either $r$ is odd, **or** there is no nonzero $G$-fixed ordinary unramified quadratic character of $K$. A sufficient test for the latter uses only inertia and Frobenius, given in §5.

Then some prime outside $P^2-4Q$ first divides $U_n$ at $n$ and has odd valuation there. The conclusion concerns the indicated choice of $n$. In particular it does not cover both parities of the index for a fixed $Q$.

## 2. Why collisions do not cost a trace equation

Suppose $B_2/B_1$ square. Multiplying by its translates gives the same comparison for any two indices in the doubling orbit. Let $m=2^k$, $k\ge2$, $k\not\equiv0,\pm1\bmod r$. Then $a,b,c,f=\eta_1,\eta_2,\eta_m,\eta_{2m}$ are distinct and stay distinct at every place above two. There is no size condition on $m$. In particular the root of unity retains exact order $N$ in characteristic two.

Use [paired conjugates, §§1–2](paired.md#1-paired-conjugates-fix-the-ordinate-sign) with twist $u=\prod_{v=a,b,c,f}(1+v)$. Each factor is a unit by the geometric sum at three. That proof uses only the stated ratios among the four branches to construct the global half and synchronize the ordinate at all places above two. In the Hilbert pairing the real calculation is unchanged. We check the odd places explicitly, since the earlier unit argument for differences need no longer apply.

The cubic roots other than zero are
$$
 R=u(a-b)(f-c),\qquad T=u(a-c)(f-b).
$$
Here $R$ is a unit since $a-b=(2-a)(1+a)$, and $2-a$ is a unit at composite squarefree conductor by $\Phi_N(1)=1$. Similarly for $c$. If $T$ is a unit at an odd place, the first Kummer coordinate $X$ of the half has even valuation. A pole has three equal valuations, and for positive valuation of $X$ the other two factors are units. At zero use $RT$, and at infinity use one. If $T$ is a nonunit, either $a=c$ or $f=b$ in the residue field. In both cases $b=f$ there since $b=a^2-2,\ f=c^2-2$. Thus the test unit $(1+b)(1+f)$ is a square in the local field by lifting its nonzero square residue. Either way the odd Hilbert factor is trivial.

Consequently the same dyadic calculation forces, with $D=\sigma^k A$,
$$
 t_k=\operatorname{Tr}\left((AD+\sum_{v=0}^{k-1}\sigma^v(A^3))(A+D)\right)=0.
$$
To see the exact reflection law put $C_j=\operatorname{Tr}(A\sigma^j A)$ and $H_j=\operatorname{Tr}(A^3\sigma^j A)$. Moving Frobenius across the trace gives
$$
 t_k=C_{k-1}+C_{k+1}+\sum_{j=1-k}^{k} H_j,
 \qquad t_{k+1}+t_k=E_{-k}+E_{k+1},
$$
since $C_{-j}=C_j$ and $E_j=C_{j-1}+C_{j-2}+H_j$. The first expression is periodic modulo $r$ since increasing $k$ by $r$ adds two full sums. It is even in $k$ by comparing the complementary sums at $k,r-k$. Also $t_0=t_1=0$ directly. Thus every excluded quartet index already has zero trace. The entire test fails exactly when the row has the stated reflection symmetry.

## 3. An unbounded family by finite differences

For each prime $\ell\mid N$ set $w_\ell=2^{v_2(\ell^2-1)-3}$ and $W=\sum_{\ell\mid N}w_\ell$. Each of the following suffices for a nonsquare ratio.

* All $\ell\equiv\pm1\bmod12$ and $W$ is a power of two.
* All $\ell\equiv3,5\bmod8$, the number of primes is a power of two and an even number of them are $\pm5\bmod12$.

For example any $2^a$ distinct primes congruent to $11\bmod24$ work for $a\ge1$. This proves the **ratio** assertion. The Lucas application still needs the separate conditions in §1.

Choose $k\ge2$ with $W=2^{k-1}$. For an odd integer $x$ prime to three let $b_k(x)$ be the coefficient sum from [the logarithmic derivative](paired.md#3-a-binary-digit-of-the-conductor). The same geometric product at positive $x$ runs over all nonidentity $x$-th roots modulo inversion. Group them by exact order and apply Möbius inversion modulo two. Since $N$ is squarefree,
$$
                    t_k=\sum_{d\mid N} b_k(d).
$$
With $m=2^k$, the cited calculation gives $b_k(-x)=b_k(x)$, period $12m$, and $b_k(x+6m)=1+b_k(x)$. These power series identities use only coprimality with six.

Choose the sign of each prime to make it one modulo three. Write $U$ for translation of the argument by multiplication by 13 modulo $12m$, and $\delta=1+U$. The residue 13 generates the classes equal to one modulo 12 by $v_2(13^{2^j}-1)=j+2$, obtained by repeated squaring. In particular $13^W\equiv1+6m\bmod12m$. On unit arguments $\delta^W b_k=1$ and $\delta^{W+1}b_k=0$.

In the first case write each signed prime as $13^{a_\ell}$ modulo $12m$. Since $w_\ell<W$, the same valuation formula gives $2^{v_2(a_\ell)}=w_\ell$. Thus $1+U^{a_\ell}$ starts with $\delta^{w_\ell}$ in the binary expansion in $\delta$. The product over all primes acts on $b_k$ as $\delta^W$ and its value at one is the divisor sum above, equal to one.

In the second case use also the translation $S$ by the class equal to one modulo three and minus one modulo $4m$. Every signed prime now acts by $U^a$ or $SU^a$ with $a$ odd. The latter occur in pairs. For a pair replace the product by
$$
 (1+SU^a)(1+SU^b)=(1+U^a)(1+U^b)+(1+S)(U^a+U^b).
$$
The extra term is divisible by $(1+S)\delta^2$ since $a,b$ are odd. In the full product every correction therefore contains $(1+S)\delta^W$, which kills $b_k$ since $S$ fixes constants. Again $t_k=1$.

**Mixed weights.** More generally it suffices that $W$ be a power of two and, within each weight, an even number of primes are $\pm5\bmod12$. Normalize signs at three as above, then apply $S$ if necessary to get one modulo four. The exponent $a$ of 13 then satisfies $2^{v_2(a)}=w_\ell$ by the same valuation calculation, since changing sign does not change $\ell^2$. Pair the terms involving $S$ within each weight $w$. The difference $a-b$ is divisible by $2w$ for two such exponents, so $U^a+U^b$ is divisible by $\delta^{2w}$. The same cancellation proves the claim.

### One unpaired weight

Here is a further family in which $W$ need not be a power of two. Call a weight unpaired when the number of primes at that weight congruent to $\pm5\bmod12$ is odd. Let $w_*$ be the largest unpaired weight. Suppose
$$
               w_*>1,\qquad W-w_*+1\text{ is a power of two}.
$$
Then the ratio is nonsquare. For instance take any $2^j-1$ distinct primes $11\bmod24$ and one prime $17\bmod24$, with $j\ge1$. The final prime has weight at least two. The number of factors need not be a power of two either. For instance $11,23,41$ have weights $1,2,2$ and only $41$ belongs to $\pm5\bmod12$. Thus $W=5$, $w_*=2$ and $W-w_*+1=4$.

Here $L$ denotes a power of two locally in this calculation, independent of the sampling stride in §1. Write $L=2^{k-1}=W-w_*+1$, $m=2L$. The key extra identity, valid for every $k\ge2$, is
$$
                   (1+S)\delta^{L-1} b_k=1.                    \tag{1}
$$
To see the consequence, choose the exponent $a$ at each prime as in the mixed-weight argument. Even when $w\ge 2L$, so the normalized action is trivial, we can choose $a=w$ since $U$ has order $2L$. Thus $1+U^a$ always has formal leading term $\delta^w$ before imposing $\delta^{2L}=0$. Write each factor with an $S$ as $(1+U^a)+(1+S)U^a$. Since $(1+S)^2=0$, the full product is a main term starting at $\delta^W$, plus $(1+S)$ times a sum of products, each replacing one factor $1+U^a$ by $U^a$. Pair equal-weight replacements as far as possible. As above, a paired sum starts at degree at least $W$. Of the unpaired terms the unique first contribution is $\delta^{W-w_*}=\delta^{L-1}$. Now $\delta^L b_k=1$, so $(1+S)\delta^L b_k=\delta^{L+1} b_k=0$. Since $W>L$, only (1) survives.

**Proof of (1).** It suffices to evaluate at one. Indeed $(1+S)\delta^{L-1}b_k$ is fixed by $U$ and $S$, and is even in the argument. Together these actions are transitive on the unit arguments. Write $\omega=t(0)$ and $V=t/\omega$ for the power series from the logarithmic derivative. Use
$$
             H_a=\frac1{1+V^a+V^{-a}}
$$
for odd integers $a$. Since $\delta^{L-1}=\sum_{e=0}^{L-1}U^e$, pair $a=13^e$ with a representative $b$ of $Sa$. Then $a,b\equiv1\bmod3$ and $b\equiv-a\bmod 4m$. We have $t^a=\omega V^a$ and $t^b\equiv\omega V^{-a}\bmod x^{4m}$. The two integer terms in $G_a+G_b$ sum to one modulo two. Using $\omega^2+\omega+1=0$ gives
$$
                  G_a+G_b\equiv\frac{x}{1+x}H_a\pmod{x^{4m+1}} .
$$
The exponents $13^e$ run through all odd residues up to sign modulo $4L$. Replacing $a$ by any such equivalent exponent leaves $H_a$ unchanged through degree $4L$, because $V^{4L}=1+O(x^{4L})$ and the derivative of $1/(1+y+y^{-1})$ vanishes at $y=1$. Thus through degree $4L+1$ the paired sum is
$$
         \frac{x}{1+x}J_L,\qquad
         J_L=\sum_{1\le a<2L,\ a\ {\rm odd}} H_a .
$$

We claim for every power of two $L\ge2$ that
$$
                   J_L=x^{4L-2}+x^{4L-1}+x^{4L}+O(x^{4L+1}).
$$
Put $u=V-1$. Then $x=u+\omega^2 u^2/(1+u)$, so $u=x+\omega^2x^2+O(x^3)$. Consequently $V+V^{-1}=u^2/(1+u)=x^2+x^3+O(x^5)$ and $H_1=1+x^2+x^3+x^4+O(x^5)$. To pass from $L$ to $2L$, pair $a$ and $4L-a$. The new argument is $V^{-a}(1+u^{4L})$. Expanding the rational function defining $H$ through second order in $u^{4L}$ gives
$$
 H_{4L-a}+H_a
       \equiv u^{4L}(H_a+H_a^2)+u^{8L}\pmod{x^{8L+1}} .
$$
Indeed its logarithmic directional derivative $y\,dH/dy$ is $H+H^2$, and the second-order coefficient is needed only at $y=1$, where $H(1+v)=1+v^2+O(v^3)$. With $L=1$ this gives $J_2=x^6+x^7+x^8+O(x^9)$. For $L\ge2$ the $L$ copies of $u^{8L}$ cancel, $J_L^2$ starts above degree $4L$ and $u^{4L}=x^{4L}+O(x^{8L})$. This proves the induction.

The paired sum through degree $4L+1$ is therefore $x^{4L-1}+x^{4L+1}$. Its coefficients at higher even exponents in $F_k$ can also be read off. Indeed $V'/V=1/(1+x)$ implies
$$
       \left(\frac{H_a}{1+x}\right)'=\left(\frac{H_a}{1+x}\right)^2,
$$
so the coefficient of $x^{2i}$ in $xH_a/(1+x)$ is the square of the coefficient of $x^i$. This identity applies to the original sum over $13^e$ through degree $5L$, the largest exponent required. Every higher even exponent halves to a degree below $4L-1$. The term $4L+1=2m+1$ occurs once in $F_k$. The term $4L-1$ never occurs, except twice when $L=2$. No larger odd exponent occurs. The resulting coefficient sum is one, proving (1).

## 4. Recovering a square ratio from failure

By [sampling](index-reduction.md) it suffices to take $L=1$. Indeed $Q^L\equiv Q\bmod8$ and $V_L$ is odd by the period three of the companion sequence modulo two. Let $s=1,-1$ at $N,2N$ respectively. Put
$$
 z=s(P^2/Q-2),\quad F=P^2-2Q-sQ\eta_1,\quad
 Y=-F/(1+\eta_1)=sQ B_1.
$$
Then $z\equiv3\bmod8$ and $Y\equiv1\bmod4$ at two since $sQ\equiv1\bmod4$.

Assume a witness is missing. By the [local argument](matched.md#1-the-parity-of-a-returning-prime) the finite valuations of $Y$ are even with a possible exception over $q$, which can occur only if $M\mid q\pm1$ for one of the signs. For now let $j$ range over the inertia group at $q$, the classes admitting a representative equal to one modulo $M$. Such $j$ fix every prime over $q$. Thus $jY/Y$ has even valuations everywhere and is unramified at two by its congruence modulo four. When the exception is impossible take all $j\in G$.

Write $S(x)$ for the negative sign bit of $Y$ at embedding $x$. Hilbert reciprocity with every unit gives orthogonality of the signs of $jY/Y$ to all unit sign rows, since every finite pairing is trivial. The same holds for each conjugate. By condition 1 the function
$$
                    S(2x)+S(x)
$$
is therefore invariant under every such $j$. If all $j$ are allowed this is constant. Otherwise it is constant on each fiber of reduction modulo $M$ up to signs.

To see these constants agree, write $x$ as a folded representative divided by $N$ in $(0,1/2)$. Up to a common bit, $S$ is the indicator of the interval between the trace cutoff for $z$ and the reference $1/3$, clipping an exterior cutoff at zero or one half. This follows from strict decrease of $2\cos(2\pi x)$. The jump at $1/3$ cancels in the binary difference under folded doubling, since folded doubling fixes that point with slope $-2$. The point itself is never sampled. Thus at most four jumps remain, the other endpoint, its two preimages and $1/6$. An exterior cutoff only reduces this count. One open interval of constancy, disregarding the unsampled point, has length at least $1/10$.

Each fiber meets this interval when $q\ge11$. Indeed the two representatives $u,-u$ modulo $M$ each give positions of spacing $1/q$ before omitting multiples of $q$. Take one position of each kind there. They cannot both be lost. Their numerators would sum to a multiple of $Mq$ strictly between zero and $N$. The only smaller possible largest prime is seven, at $N=35$, where five divides neither six nor eight. Thus no extra size condition is needed.

The common bit is zero. Otherwise the four arguments $1,2,4,8$ divided by $N$ alternate in membership of one interval, impossible. The interval of disagreement is now doubling invariant. If it lies below $1/3$, its largest folded unit moves strictly higher under doubling. If above, its smallest moves strictly lower. Both are impossible. Thus $Y$ has constant sign. By the [return parity lemma](matched.md#1-the-parity-of-a-returning-prime) all its finite valuations are even also in the possible return case.

Write $y=[Y]$ additively in the group of square classes and $\delta=1+\sigma$. For every $h\in G$, $(1+h)y$ is totally positive and unramified at every finite place. It belongs by Kummer and class field theory to the space $C$ of ordinary unramified quadratic characters. The class of $Y$ itself need not be totally positive.

For each $g\in G$ we have
$$
                     (1+g)^3\delta C=0.                 \tag{2}
$$
Indeed take as functional the sum of real sign bits at the identity and $g$. It kills signs and every unit class becoming square over $\mathbb Q(i,\zeta_N)$, since all the latter classes are invariant. Its row is the reversed sign row times $1+g$, up to translation. [Polarization](polarization.md#1-the-statement) supplies the additional factor $(1+g)^2$ on the ordinary class group modulo doubles. Passing to the dual reverses indices, changing the outside factors only by translations. Sum the resulting relations using condition 1. A constant sign row causes no problem since $1+g$ kills it.

If $r$ is odd, take $g=\sigma$ in (2). Since $\delta y\in C$, this gives $\delta^5 y=0$, hence $(1+\sigma^8)y=0$. The powers $\sigma^8$ and $\sigma$ generate the same subgroup, giving $\delta y=0$.

If $C^G=0$, equation (2) implies $\delta C=0$. Otherwise take a nonzero element of $\delta C$ and go through the generators $g$ of $G$, applying the largest power of $1+g$ leaving the current element nonzero. Such a power exists by (2). Each step gives invariance under one more generator and preserves previous invariances by commutativity. This would give a nonzero fixed character. Finally
$$
                 (1+h)\delta y=\delta(1+h)y=0
$$
for every $h$, so $\delta y$ itself belongs to $C^G$ and vanishes. In both arguments $B_2/B_1$ would be square, contrary to §2.

## 5. A local sufficient condition for the fixed space to vanish

Put $V=G/G^2$. In $\bigwedge^2_{\mathbb F_2}V$ form the products of the image of each inertia generator at $\ell\mid N$ with the image of a lift of its Frobenius. The latter may be represented by one modulo $\ell$ and $\ell$ modulo $N/\ell$. The wedge is independent of the lift. If these products span the exterior square then $C^G=0$.

Indeed a nonzero fixed character would cut out a totally real quadratic extension of $K$ unramified at every finite place and Galois over $\mathbb Q$. The kernel over $K$ is central of order two, so commutation of lifts defines an alternating bilinear form on $V$. At each ramified prime the inertia upstairs maps isomorphically onto inertia downstairs by unramifiedness. Every element of the decomposition group centralizes inertia, since it does so downstairs and inertia injects. Thus the form vanishes on all the displayed products. Spanning would make the extension abelian over $\mathbb Q$. Its conductor divides $N$ since it is unramified away from $N$ and tamely ramified there with the same inertia as $K$. Kronecker–Weber and total reality place it inside $K$, a contradiction.

In particular this works for cyclic Sylow two subgroup. At $N=pq$ that includes either prime being three modulo four. If both are one modulo four, $V$ has the two quadratic residue bits as coordinates. Inertia at $q$ and the lift of $q$ generate it if $q$ is a nonsquare modulo $p$, equivalently if $p$ is a nonsquare modulo $q$. This argument removes the odd-order requirement even when the whole group is noncyclic.

## 6. Checks and limitations

Run **python3 audit_paired_support.py** with SymPy. The [calculation](audit_paired_support.py) represents $A$ by the sum of powers of $\zeta_N^3$ with exponents strictly between $N/3$ and $2N/3$, by the [folded identity](fourth-powers.md#3-why-the-digit-can-supply-its-own-signs). For each symmetric pair of powers the real trace modulo two is the indicator that its index is coprime to $N$, by the Ramanujan sum at squarefree conductor. The constant has even trace. Up to $k=8$ each queried value is checked independently against the divisor sum from §3. The script also checks (1) for $2\le k\le8$.

* All 851 eligible composite $N\le5000$ had a nonzero trace. Of these 349 separated at $k=2$. At 329 the first success is $k=8$, even though $2^{k+1}+2=514>329$. At 2263 it takes $k=12$.
* Among the 170 eligible supports through 1200, 72 passed condition 1. Of these 12 had odd doubling order. Including the cyclic Sylow test raised this to 56 and using inertia raised it to 72. These are cumulative counts for this argument, with overlap with earlier results.
* On the same 170 supports the [fourth-power test](fourth-powers.md) with $a=3,5$ where allowed, using each eligible divisor and the single-shift test, covered 48. The overlap with the 72 was 22. The union is 98. Adding the [transitive halving certificates](composite-half.md) gives 100, including 655. For the last comparison the script takes the list of certified supports as input. Run the two checks in the halving note to verify those certificates. These figures concern the specific coefficient and index choices of §1. The remaining 70 are misses of these tests, without any claim about other arguments.

[OddBridge.lean](OddBridge.lean) checks the folded interval argument, the odd-order implication and the last passage from all directions to one square ratio, given their algebraic hypotheses. From the project at **../../lean** run **lake env lean -DwarningAsError=true ../lucas-frontier/sieve/OddBridge.lean**. Lean 4.24.0 reported only standard axioms. The local calculations, polarization, class field arguments and trace obstruction remain paper proofs needing review. We have neither ruled out reflection symmetry for every support nor proved that every failure would force the ratio to be square. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with arguments, tests and writing.
