# A density-one sign theorem uniform in the missing primes

Research draft for review. This is a statement about the actual common sign test. It does not use an arithmetic density theorem for Lucas sequences. It strengthens the quantifier on the missing set in a density-one version of the [scaling problem](scaling.md). It leaves open the exclusion of every sufficiently large exceptional support for any given fixed set.

## 1. Statement

Write $L=\log\log X$ with natural logarithms and $c=10^{-4}$. For **all but $o(X)$ integers $n\le X$**, let $d$ be the product of the distinct odd primes dividing $n$. Simultaneously for **every** set $S$ of odd primes disjoint from $d$ satisfying
$$
                        \prod_{s\in S}s\le \exp(c\sqrt L),
$$
and every odd $m$ of radical $d$, one has for each $t\in\{2,4,8\}$
$$
                    \delta_t\prod_{s\in S}\delta_s T_m(x,u)=1
$$
for some $x$ and positive odd unit $u$ (possibly depending on $m,S,t$). In particular this holds for density one of odd squarefree supports ordered by product, since there are $\gg X$ of them through $X$. The constant is only for convenience. Taking $t=8$ also certifies the operator $1+\sigma_2+\sigma_4$ in [Low turns](low-turns.md), since multiplying by $1+\sigma_2$ gives $1+\sigma_8$.

Here $T_m(x,u)$ is the sum of $\lfloor jxu/m\rfloor-\lfloor jx/m\rfloor$ modulo two over $m/4<j<m/2$, $(j,m)=1$. All arguments $x$ are permitted. A difference $\delta_t$ adds the value at $tx$ to the value at $x$.

We use the quotient and tree polynomial from [Tree extension](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/tree_extension.md). The extra ingredients are a bound on annihilating linear forms, a separation of exponents modulo sixteen, and estimates justifying random Legendre symbols at the required scales. The moderate primes will be handled as a group. The very small and very large primes and the missing set will be treated separately, with no assumption of probabilistic independence between these two steps.

## 2. Algebraic certificate

For an odd squarefree divisor $M>1$ of $d$, projecting to $M$ inserts a difference for every prime in $d/M$. Indeed put $x=(m/M)y$, allow all upper-quarter positions prime to $M$, then delete the multiples of these extra primes by inclusion-exclusion. In each term the remaining interval has odd multiplier and folds onto the quarter at $M$ by periodicity and reflection, since $u$ is odd. Units lift by CRT. Thus failure implies vanishing at $M$ with the list $W=S\cup\{p:p\mid d/M\}$.

Suppose $M$ has $k$ prime factors $p_i$, all $1\bmod 8$. Let $h_i=2^{v_2(p_i-1)-1}$ and
$$
 R=\mathbb F_2[x_1,\ldots,x_k]/(x_i^{h_i}).
$$
Send each local primitive root to $1+x_i$, giving a quotient of the group algebra of $(\mathbb Z/M)^\times/\{\pm1\}$. Let $E$ be the image of the signature $j\mapsto\lfloor ju/M\rfloor\bmod2$ with an odd unit $u$ nonsquare at just the first prime, chosen by CRT, and use $*$ for inversion. A miss implies
$$
                   \delta_{16} E^*E\prod_{s\in W}\delta_s=0                 \tag{1}
$$
in this quotient, where $\delta_s=1+[s]$ in the algebra. Indeed the quarter vector $C(j)=[M/4<|j|_M]$ pairs to zero after the indicated test differences against every translate of this signature. For the signature $e(j)=\lfloor ju/M\rfloor\bmod2$ on $1\le j<M$, one has $C(uj)+C(j)=e(2j)+e(4j)$ by writing $C(j)=\lfloor 2j/M\rfloor+\lfloor4j/M\rfloor\bmod2$ and reducing arguments of $e$ modulo $M$. All translates pair to zero. Consequently before projection we obtain the vanishing product with $\delta_2\delta_t$ in place of $\delta_{16}$, since inverting any difference introduces only a unit. In the quotient $\delta_2\delta_t$ equals $\delta_2^2$, $\delta_2^3$, or $\delta_2^2(1+[2]+[4])$ according as $t=2,4,8$. The last parenthesis has constant term one and is therefore invertible. In every case a further multiplication yields (1) since $\delta_2^4=\delta_{16}$. This is the top-level argument in [All levels](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/all-levels.md).

Let $b_i(t)$ be the nonsquare bit at $p_i$, $l_t=\sum b_i(t)x_i$, and join vertices $i,j$ when $b_i(p_j)=1$, an undirected graph. There are no terms of $E$ below degree $k-1$. For $k\ge2$ its degree-$k-1$ part is
$$
          H=x_1\sum_{\text{spanning trees }T}\prod_i x_i^{\deg_T(i)-1}.
$$
At a singleton the constant term is the nonsquare bit of $u$ by Gauss’s lemma in its floor form for odd multipliers. More generally for any choice of $u$ replace the factor $x_1$ by the sum of the variables where $u$ is a nonsquare. This includes zero if no such variables remain after a deletion. To recall the proof, setting $x_i=0$ sums over a fiber and gives a difference by $p_i$ applied to the smaller signature. Indeed for $N=M/p_i$ and $1\le j<N$, summing $\lfloor(j+aN)u/M\rfloor$ over $0\le a<p_i$ gives $\lfloor ju/N\rfloor+(u-1)(p_i-1)/2$ since multiplication by $u$ permutes residues modulo $p_i$. The correction is even. Delete the unique lift divisible by $p_i$ to obtain the difference, up to a unit. The lowest part of the difference is $l_{p_i}$ on the other variables. The restrictions at $x_i=0$ determine all terms below degree $k$ and give the leaf-deletion rule for trees, including the case of two vertices. Inversion preserves the leading part. For a connected graph $H$ is nonzero before truncation. Assign vertex weights $2^i$ and each edge the sum of its endpoint weights. Edge weights are distinct so the maximum-weight spanning tree is unique, and another tree with identical degrees would have the same weight.

The difference by 16 has no terms below degree eight, with degree-eight part $C_8=\sum_i c_i x_i^8$, where $c_i=1$ if $h_i\ge16$ and 2 is not a fourth power at $p_i$. This follows by writing 2 as an even power of a local generator.

### Separating three types of factors

Write $W=U\sqcup V$. Suppose the vectors for $V$ are linearly independent. Assume all $h_i\ge16$ and the polynomial
$$
                    P=H\prod_{s\in U}l_s
$$
survives in the smaller quotient with lengths $h_i/16$. If $C_8\ne0$, (1) is impossible. Indeed its candidate lowest part is $C_8 H^2\prod_{s\in W}l_s$. Multiply this part by $H^{14}\prod_{s\in U} l_s^{15}$ to get
$$
                       P^{16} C_8\prod_{s\in V}l_s.
$$
Take a surviving monomial $x^a$ of $P$, a nonzero $c_j$, and a nonsingular column minor $I$ of size $|V|$ in the bit matrix for $V$. The monomial $x^{16a}x_j^8\prod_{i\in I}x_i$ survives and has coefficient one. Exactly $|V|$ exponents are odd, forcing the product of linear forms for $V$ to supply the squarefree minor. Reduction of the remaining exponents modulo sixteen then forces $j$, and hence $a$. This argument works for every independent $V$, irrespective of its dependence on the other data.

If $C_8=0$, it suffices to have **one** $p_*\in U$ with $p_*\equiv33\bmod64$ and 2 not a fourth power there. Promote it to $M$, choosing $u$ square there. In the new ring the degree-eight part is exactly $x_*^8$. At $x_*=0$ the new tree part restricts to $Hl_{p_*}$. Thus the coefficient of $x_*^8$ in the candidate lowest part of (1) is
$$
              (Hl_{p_*})^2\prod_{s\in U\setminus\{p_*\}} l_s\prod_{s\in V}l_s .
$$
Multiply by $(Hl_{p_*})^{14}\prod_{s\in U\setminus\{p_*\}}l_s^{15}$ and repeat the same argument without $C_8$.

### A bound on the annihilator of a homogeneous element

Use lengths $g_i=h_i/16$, powers of two. For a nonzero homogeneous element of degree $D$ in that smaller quotient, let $r$ be the dimension of the space of linear forms annihilating it. Then
$$
                      D\ge\sum_{j=1}^r(g_{(j)}-1),                  \tag{2}
$$
where the $g_{(j)}$ are the lengths in increasing order. To prove this, echelonize the linear forms with columns ordered from larger to smaller lengths. Changing the pivot variables to the corresponding forms is a triangular automorphism of the ring, because the $g_i$th power of any combination of variables of length at most $g_i$ is zero. In the new basis the element must contain the top power of every pivot variable in every monomial. This proves (2).

In particular if $\sum(g_i-1)\gg L\log L$, $\max g_i\le L^{0.9}$ and $D\le3L$, the codimension $k-r$ is $\gg L^{0.1}\log L$. Thus a fresh uniform random linear form kills the element with probability at most $2^{-\Omega(L^{0.1}\log L)}$. The bound applies conditionally after any previous successful multiplications.

## 3. The prime ranges

Choose an integer $n$ uniformly through $X$. Put
$$
 Z=\exp(L^4),\quad Y=X^{1/L^5},\quad Y_0=X^{1/L^6}.
$$
Call the prime factors in $[Z,Y]$ moderate. Select as vertices **all** primes of $n$ in the deterministic set
$$
 \mathcal P=\{p\in[Z,Y_0]: j_0\le v_2(p-1)\le j_1\},\quad
 j_0=\lceil(\log_2 L)/2\rceil+5,\quad j_1=\lfloor0.9\log_2 L\rfloor.
$$
Their product is $M$. Other moderate prime factors form $U$. All remaining odd prime factors, together with $S$, form $V$. In particular every permitted $S$ lies below $Z$ for large $X$.

Here are high probability facts as $X\to\infty$.

* There are at most $2L$ moderate factors and at most $L^{0.04}$ distinct prime factors outside that range. This follows from the prime reciprocal sum, the second moment on $[Z,Y]$ and Markov outside, where the expectation is $O(\log L)$.
* Put $\mu=\sum_{p\in\mathcal P}1/p$. For large $X$, $\sqrt L/40\le\mu\le\sqrt L/12$. With probability tending to one, $0.9\mu\le k\le1.1\mu$ and $\sum(g_i-1)\gg L\log L$. Indeed for each allowed $j$ the reciprocal mass of the class $1+2^j\bmod 2^{j+1}$ is
$$
                       (L-O(\log L))2^{-j}+O(\log L),              \tag{3}
$$
as justified below. Summation gives the stated bounds. Weighting by $2^{j-5}-1$ gives expected total capacity $\asymp L\log L$ and variance $O(L^{1.9}\log L)$. These second moments use $\mathbb P(a\mid n)=1/a+O(1/X)$ and products of at most two primes below $Y$, so the total rounding errors are negligible. In particular $k-1<\min g_i$, since $\min g_i\ge\sqrt L$.
* With probability tending to one a prime $p_*$ as above is available among $U$. The class has positive prime density by Chebotarev applied to $\mathbb Q(\zeta_{64},2^{1/4})$. The Frobenius class at 97 works, since $2^{24}=-1\bmod97$. Its reciprocal mass in $[Z,Y]$ tends to infinity by partial summation, and the same second-moment argument applies. This does not require independence from any other event.

We record details for the uniform character estimates used here and in §5. For $b$ equal to $Y_0$ or $Z$, and a Dirichlet character $\chi$ modulo $q$, the sum $\sum_{p\le b}\operatorname{Re}\chi(p)/p$ differs from $\log|L(1+1/\log b,\chi)|$ by $O(1)$ uniformly by the Euler product, partial summation and the elementary prime upper bound. For nonprincipal $\chi$, periodic cancellation after $q$ gives $|L(\sigma,\chi)|\ll\log(2q)$ and $|L'(\sigma,\chi)|\ll\log^2(2q)$ on $1\le\sigma\le2$. If $\chi$ is nonreal, $|\log|L(\sigma,\chi)||\ll1+\log\log(3q)$ there. Indeed $3+4\cos t+\cos 2t\ge0$ in the Euler product gives
$$
 |L(1+\delta,\chi)|^4\ge\zeta(1+\delta)^{-3}|L(1+\delta,\chi^2)|^{-1}
 \gg \delta^3/\log(2q)
$$
for $0<\delta\le1$. For $\delta\ge(\log(2q))^{-12}$ this suffices, and for smaller $\delta$ use the derivative bound from that threshold, with error $O((\log(2q))^{-10})$ against a lower bound of order $(\log(2q))^{-37/4}$. Bounded conductors use ordinary Dirichlet nonvanishing.

To obtain (3), expand the residue indicator by characters modulo $2^{j+1}$. The class representative has order two, so all coefficients are real before averaging. Nonprincipal real characters factor through modulus 8 and are harmless by fixed-conductor nonvanishing. Nonreal characters have the above two-sided estimate. The principal term uses Mertens' prime reciprocal sum.

## 4. Justifying the random Legendre columns

With probability tending to one the graph of the $k$ selected vertices is connected and $P$ survives at lengths $g_i$. Here is a counting argument to justify applying independent bits to these conditions. No assertion of literal independence of primes is needed.

First discard samples having two distinct moderate prime factors within a factor $\exp(2L^3)$ of one another. Their probability is
$$
 \ll \sum_{p\ge Z}\frac1p\frac{L^3}{\log p}\ll L^3/\log Z=o(1)
$$
by summing over dyadic intervals for the second prime. Partition $[Z,Y]$ into dyadic bins, split at $Y_0$ if needed. On the retained samples the occupied bins are distinct and any two have scale ratio at least $\exp(L^3)$ for large $X$.

For a specified exact set of at most $2L$ moderate factors with product $a$, the probability is
$$
                         \ll e^{-\lambda}/a,\qquad
 \lambda=\sum_{Z\le p\le Y}1/p .
$$
Indeed require divisibility by $a$ and sieve out all other moderate primes by upper Bonferroni inclusion-exclusion through an even order near $20L$. The omitted reciprocal tail is bounded by $\sum_{i>20L-2}\lambda^i/i!=o(e^{-\lambda})$ and all rounding errors total $O(Y^{21L}/X)=o(e^{-\lambda}/a)$ uniformly. The product of the excluded-prime factors is $O(e^{-\lambda})$ because the specified set has reciprocal mass at most $2L/Z$.

For each choice of occupied bins and each classification by $j$ (or non-vertex), use reciprocal weights $1/a$. Fix any nonempty subset of the edge bits between vertices or between vertices and $U$. The weighted signed sum over these prime tuples is $O(\exp(-\Omega(L^3)))$. Indeed fix all variables except the two at one selected edge. All other factors now separate into bounded weights in those two variables. The edge is the Jacobi symbol $(q/p)$ for the smaller variable $p\asymp P$ and larger $q\asymp Q$ by reciprocity, since one endpoint is $1\bmod4$. For arbitrary weights bounded by one the bilinear sum divided by $PQ$ has magnitude
$$
                 \ll P^{-1/2}+(P\log(2P)/Q)^{1/2}.                 \tag{4}
$$
Apply Cauchy in $q$, extend the absolute-square sum to all integers in its interval, and expand the two smaller prime variables. Equal primes give $O(PQ)$ in that square sum and distinct primes give $O(P^3\log(2P))$ by Pólya–Vinogradov for the quadratic character modulo their product. This proves (4), including reciprocal weights after rescaling. The other variables cost at most $\exp(O(L\log L))$. Since $P\gg Z$, $Q/P\ge\exp(L^3)$ and $\log P\le e^L$, the estimate follows.

There are at most $\exp(O(L^2))$ choices of bins, classifications and binary Fourier subsets, since there are $O(e^L)$ bins and at most $2L$ vertices and columns combined. Expand the indicator of the bad graph or product event in characters of the finite binary cube. Each coefficient has magnitude at most one. Hence the total contribution of nonconstant Fourier terms is $o(1)$ even after summing. The constant term is the probability of the bad event for independent fair bits. Under the numerical restrictions of §3 this tends to zero uniformly. Indeed a random graph on $k$ vertices is disconnected with probability at most $\sum_{a=1}^{\lfloor k/2\rfloor}\binom ka2^{-a(k-a)}=o(1)$. On connectivity the initial tree polynomial survives because $\min g_i>k-1$. Apply (2) at most $2L$ times with degree at most $3L$. Finally $\sum 1/a\le\prod_{Z\le p\le Y}(1+1/p)\le e^\lambda$ over all exact configurations. Thus the sieve prefactor cancels and the probability bound follows.

## 5. Independent columns for the remaining primes

A dependent set of vectors in $V$ would give a nonempty squarefree product $A$ of the relevant odd primes with
$$
                         (A/p)=+1
$$
at every selected vertex $p$. We now rule this out with probability tending to one, simultaneously for all permitted $S$.

On the high-probability event of §3, write $A=ab$, where $a\le\exp(c\sqrt L)$ is the part from $S$ and $b$ is a product of at most $L^{0.04}$ distinct prime divisors of $n$ outside the moderate range. Both are odd and squarefree and they are coprime. Include the possibilities $a=1$ or $b=1$, but exclude $ab=1$. In upper bounds the total cost of summing over $a$ and $b$ with weight $1/b$ is at most
$$
 \exp(c\sqrt L)\sum_{j\le L^{0.04}} (O(\log L))^j
                          \le \exp(c\sqrt L+o(\sqrt L)).            \tag{5}
$$

Put $K_0=\lfloor0.9\mu\rfloor$ and $r=\lfloor\mu/4\rfloor$. A bad product on an integer with $k\ge K_0$ provides at least $\binom{K_0}r$ subsets of $r$ vertices where all symbols are $+1$. Divisibility by $b$ and the chosen distinct vertices has probability at most $1/(b\prod p_i)$. Thus it suffices to sum, over the products in (5), the quantities
$$
 \frac{1}{b\,r!\binom{K_0}r}
       \sum_{\substack{p_1,\ldots,p_r\in\mathcal P\\\text{distinct}}}
       \prod_{i=1}^r\frac{1+(A/p_i)}{2p_i}.                         \tag{6}
$$

**No large prime in $b$.** Then $\log A=O(L^5)$ since each prime factor of $b$ is below $Z$. Uniformly for all these $A$ we have
$$
                    \sum_{p\in\mathcal P}\frac{(A/p)}p=o(\mu)
                    \quad\text{as an upper bound}.                  \tag{7}
$$
Indeed the Jacobi symbol is a nonprincipal quadratic character of modulus dividing $4A$ with an odd prime in its conductor. Twist it by the dyadic characters used in (3), so none of the twists is principal. The nonreal twists contribute $O(\log L)$ per residue class by §3. Every real twist has **positive** sign in the character expansion, since every real dyadic character is 1 at $1+2^j$ for $j\ge3$. For these twists we need only an upper bound. Sum to $Y_0$ using the uniform upper bound on $|L(\sigma,\chi)|$ and remove the initial range up to $Z$ trivially at cost $O(\log\log Z)=O(\log L)$. Summing the $O(\log L)$ classes proves (7), with no lower bound on real quadratic $L$-values.

Dropping distinctness now bounds the inner sum in (6) by $(0.51\mu)^r$ for large $X$. After division by $r!\binom{K_0}r$ the ratio is at most $(0.51/0.64)^r$. Since $r\ge\sqrt L/180$ eventually, this beats (5).

**Some prime $q>Y$ divides $b$.** Expand the $r$ factors $1+(A/p_i)$. The constant term in (6) satisfies the same bound with 0.50 in place of 0.51. To estimate the other terms in aggregate, designate the largest prime factor $q$ of $b$ and fix the remaining factors. In any nonconstant term choose one index $i$ with symbol present. Fix the other $p_j$. The only joint dependence of $q$ and $p_i$ in the signed summand is $(q/p_i)$, since $A=a(b/q)q$. All exclusions such as distinctness and largest prime are absorbed by weights in the separate variables. Apply (4) in dyadic bins for $p_i,q$ with $P\gg Z$ and $Q/P\gg Y/Y_0$. The bound is $O(\exp(-\Omega(L^4)))$ since $\log(Y/Y_0)\gg e^L/L^5$. The number of pairs of bins is $O(e^{2L})$ and all other choices, with reciprocal weights, cost at most $\exp(O(L\log L))$ even if the normalizing factorials are dropped. This proves the required $o(1)$ estimate for nonconstant terms.

## 6. Conclusion and limits

The events proved in §§3–5 hold together by a union bound. They imply the certificate of §2, proving the theorem. Conditioning on odd squarefree $n$ preserves a density-one assertion. A finite number of prescribed prime-divisibility or fixed congruence conditions of positive density can also be imposed.

This gives a rigorous simultaneous sign result with no constraint on the number or sizes of the prime factors of a typical support. In the Lucas coefficient domains where a successful sign test implies a witness, the conclusion applies simultaneously to all missing sets in the size range, subject to the arithmetic hypotheses and size restrictions of those transfers. The argument gives no guarantee at an individual sparse support, including prime levels. The most important unresolved issue for the scaling target is control of the exceptional supports, not the growth rate of the uniform bound on $S$.

**Review priorities.** Check the $x_*^8$ coefficient when a prime is promoted, the one-sided real-character estimate (7), and the passage from exact moderate support to independent Legendre columns. [The checker](check_simultaneous_density.py) exercises the finite algebra only. It cannot verify the asymptotic argument or the arithmetic transfers.
