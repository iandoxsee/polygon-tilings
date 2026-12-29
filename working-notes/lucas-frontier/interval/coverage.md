# How many additional primes work?

**A proposed exact density for the test in [Projecting from many prime factors to one](composite.md).** Fix any finite set $S$ of odd primes and odd squarefree $D\ge1$. Write $T$ for the set of prime divisors of $D$. One can count the additional primes $p$ passing that test simultaneously for every subset of $S$. Under the arithmetic hypotheses in the linked draft, these are primes at which the draft gives a witness for **every** $n=p^a\prod_{r\in S}r^{b_r}$, where $a\ge1$ and $b_r\ge0$. The density computed here is for this sufficient condition, among primes. The actual proportion for the Lucas property could be higher.

For instance, $P=72,Q=1189$ permits the following comparison. The last column divides counts by all 78,498 primes through one million.

| $S$ | Earlier subfamily from §3 | Full test | Observed |
|---|---:|---:|---:|
| Empty | $1/64$ | $169/1680$ | 7,881 (10.04%) |
| $3,5,7,11$ | $1/2048$ | 3.698% | 2,900 (3.694%) |
| $3,5,7,11,13,17,19,23$ | $1/32768$ | 2.147% | 1,704 (2.171%) |

See [Python code](coverage.py) and [exact fractions](coverage.txt). The code uses only standard Python 3.10+ and runs as `python3 coverage.py`. It checks small distributions against enumeration of exponent assignments and computes the observed counts by modular exponentiation.

## 1. Formula

Use independent positive dyadic random variables $Z_t$, one for each $t\in\{2\}\cup S\cup T$, with
$$
 \Pr(Z_t=2^i)=2^{-i-1},\qquad i\ge0.
$$
When $S$ and $T$ overlap, use **the same** variable for the same prime. Put
$$
 W=2Z_2+\sum_{r\in S} Z_r+
 \max\big(\{1\}\cup\{Z_\ell:\ell\in T\}\cup\{2Z_2:D\equiv3\bmod4\}\big).
$$
Then the natural density of primes meeting condition (1) there for all subsets is the rational number
$$
 \delta(S,D)=\sum_{b\ge2}2^{-b-1}\Pr(W<2^b)
             =\mathbb E\big[2^{-1-\lfloor\log_2 W\rfloor}\big].
$$
Moreover with $r=|S|$ and $t=|T|$,
$$
 \delta(S,D)\asymp \frac{1}{1+r\log(2+r)+t}
$$
with absolute constants. The order estimate concerns the individual limiting densities. It does not assert uniform convergence when the parameters vary with a prime cutoff.

## 2. Why the independent variables are valid

Omit the finitely many primes in $\{2\}\cup S\cup T$. At a prime $p$ with $h=2^b\ge4$ the exact power of two dividing $(p-1)/2$, the simultaneous test is the one for $d=\prod_{r\in S}r$ by monotonicity. The condition on $p$ is $p\equiv1+2h\bmod 4h$, a class of density $1/(2h)$.

Let $F=\mathbb Q(\zeta_{4h})$ and
$$
 L=F\big(2^{1/h},\ell^{1/h}:\ell\in S\cup T\big),
$$
including $2^{1/h}$ even for an empty union. This is Galois over $\mathbb Q$. Its degree over $F$ is $(h/2)h^{|S\cup T|}$. Indeed $\sqrt2\in F$ but $\sqrt[4]2\notin F$ because the real quartic field is not normal and every subfield of an abelian extension is normal. The degree of adjoining $2^{1/h}$ is therefore $h/2$. Its automorphisms act by a subgroup of $\mu_{h/2}$, and a proper subgroup would fix the fourth root of 2. Adjoining the odd radicals in any order multiplies the degree by $h$ each time, by Eisenstein at a prime over the next odd prime, which is still unramified by the discriminants of the earlier polynomials.

The automorphism prescribed on $F$ fixes $\mu_h$ and $\sqrt2$. Its lifts to $L$ multiply each chosen radical by an $h$th root of unity with an unrestricted exponent modulo $h$ for odd primes and an even exponent for 2. By the degree count these possibilities occur independently and uniformly when counting lifts. For Frobenius at $p$, the multiplier reduces to $u^{(p-1)/h}$ for the radical of $u$. Its order in $\mu_h$ is $h/c_p(u)$. These orders are invariant under conjugation because Frobenius fixes $\mu_h$ and conjugation merely changes the primitive root used to measure them. Chebotarev thus gives precisely the distribution of the costs among the primes of this progression. For odd $u$ the gcd of $h$ with a uniform exponent has the law of $\min(h,Z_u)$. For 2 use $\min(h,2Z_2)$.

Truncation at $h$ changes nothing in the test with strict upper bound $h$. Summing over layers is justified because the remaining primes with $h\ge2^B$ belong to one progression modulo $2^{B+1}$ of density $2^{-B}$. This proves the first formula. For the second sum the geometric tail at each $W\ge3$.

## 3. Exact rationality

Write $q=r+2$. The sum defining $W$ has $q$ terms, all powers of two, including the maximum as a single term. To decide whether the sum reaches $h$, cap terms at $h$ and set to zero every term strictly below $h/2^{q-1}$. Indeed if the sum reaches $h$, repeatedly combining equal smaller terms must produce $h$. Otherwise the remaining distinct powers below $h$ would sum to less than $h$. A binary tree of these combinations with at most $q$ leaves has depth at most $q-1$, so no smaller term was needed. The same truncation can be made before taking the maximum.

For $h\ge2^q$ there are now just the bins $h,h/2,\ldots,h/2^{q-1},0$. For $Z_u$ their probabilities are $1/h$ at $h$, $2^{i-1}/h$ at $h/2^i$ for $1\le i\le q-1$, and the remaining mass at zero. For $2Z_2$ double each positive-bin probability. The fixed 1 drops to zero. After scaling by $h$, success depends only on the bins. Hence $\Pr(W<h)$ is a polynomial in $1/h$ of degree at most $1+|S\cup T|$ for these layers. The code recovers the polynomial by rational interpolation and sums each monomial as a geometric series.

## 4. Size of the density

It suffices to bound $\mathbb E(1/W)$ since the two quantities differ by at most a factor of two. The tail of each $Z$ satisfies $1/(2x)\le\Pr(Z\ge x)\le1/x$ for $x\ge1$. For the lower bound, except on an event of probability at most $1/8$, the $r$ summands indexed by $S$ are all at most $16(r+1)$. Their sum with each variable capped there has expectation $O(r\log(2+r))$. By Markov, with probability at least $7/8$ the capped sum is at most eight times this expectation. Also $\max_{\ell\in T} Z_\ell\le16(t+1)$ and $Z_2\le16$ each fail with probability at most $1/8$ (omit the empty maximum). Thus with probability at least $1/2$ all bounds hold at once.

For the upper bound, $W\ge\max_{\ell\in T}Z_\ell$ gives $\Pr(1/W>y)\le e^{-ty/2}$ for $0<y<1$. Integration gives $O(1/(1+t))$. For $r\ge2$, cap the summands indexed by $S$ at $r$. Each has mean $\asymp\log(2+r)$ and second moment $O(r)$ by dyadic summation. Independence gives variance $O(r^2)$ for their sum. The probability of falling below half its mean is $O(1/\log^2(2+r))$ by Chebyshev. On that event still $W\ge r$, so the whole expectation is $O(1/(r\log(2+r)))$. Combine both bounds and $W\ge3$ to finish.
