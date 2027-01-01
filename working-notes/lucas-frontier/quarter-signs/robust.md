# Deleting primes of any size

This extension of [Simultaneous density](simultaneous-density.md) allows deletions chosen after seeing the support, including the largest prime. It exhibits a small divisor that certifies a whole interval of supports.

## Statement

Let $L=\log\log X$, $c=10^{-4}$ and $\eta=2^{-300}$. For all but $o(X)$ integers $n\le X$, write $d$ for their odd radical. **Simultaneously** allow the following choices.

1. Delete any set of at most $\eta\sqrt L$ prime factors of $d$, with no size constraint. Call the resulting product $d_0$.
2. Adjoin any set $A$ of new odd primes, and choose any set $S$ of odd primes missing from the resulting product $d'$. Require $\prod_{r\in A\cup S} r\le\exp(c\sqrt L)$.
3. At every odd $m$ of radical $d'$, each sign test $\delta_t\prod_{s\in S}\delta_s T_m$ for $t=2,4,8$ has a nonzero value. The inputs may depend on the choices.

In fact after step 1, one can choose a divisor $M$ of $d_0$ with at most $\sqrt L$ prime factors such that **every** $d_1$ between $M$ and $d_0$ for divisibility can replace $d_0$ in step 2. This permits further deletions. The conclusion holds with probability tending to one even when restricting to squarefree odd starting integers. The constants are chosen for a transparent asymptotic proof. There is no usable numerical threshold here.

## Proof

Keep the notation of the linked article, but stop the dyadic bands at $j_1=j_0+255$. Formula (3) gives the same bounds $\sqrt L/40\le\mu\le\sqrt L/12$ eventually. The capacity $\sum_i(g_i-1)$ now has expectation $(8+o(1))L$, since each band contributes $(1/32+o(1))L$, and variance $O(L^{3/2})$ with a large absolute constant by the same second-moment argument. Also $\sqrt L\le g_i\le2^{256}\sqrt L$. With high probability the initial capacity is at least $7L$, $0.9\mu\le k\le1.1\mu$, and there are more than $\eta\sqrt L$ available promotion primes. For the latter use the positive density in §3, which gives mean asymptotic to a positive constant times $L$ and variance $O(L)$.

Consider all ways to omit up to $\eta\sqrt L$ vertices. The retained capacity is at least $6L$ and the retained number of vertices is at least $0.89\mu$ eventually. On the independent binary cube in §4 each fixed retained graph is connected except with probability at most $\sum_{a\ge1}(k2^{-0.89\mu/2})^a$. Its tree polynomial then survives since its degree is below every $g_i$. Multiply it by **all** original nonvertex moderate columns $U$, even for primes that will be deleted. At each multiplication the degree is at most $3L$. The annihilator bound (2) gives codimension at least $3\cdot2^{-256}\sqrt L$, since at least $3L$ of capacity must lie outside the pivot columns. Thus the probability of any multiplication failure for this retained set is at most $2L\,2^{-3\cdot2^{-256}\sqrt L}$.

There are at most $\exp((\eta\log(e/\eta)+o(1))\sqrt L)$ omitted sets by the binomial bound, since $k\le\sqrt L$. Both failure bounds survive the union bound. Apply the binary Fourier counting argument of §4 to the single bad event that *any* of these choices fails. Its Fourier coefficients are still bounded by one, the number of involved bits has not increased, and the reciprocal sieve argument is unchanged. This step permits the omitted vertices to depend on the integer sampled.

For §5 it suffices that no admissible product has symbol $+1$ at all but $\eta\sqrt L$ vertices. Any such product gives at least $\binom{\lfloor0.89\mu\rfloor}{r}$ successful subsets for $r=\lfloor\mu/4\rfloor$. Replace $0.9$ by $0.89$ there and the lower factor $0.64$ by $0.63$. The exponential saving still wins because $\log(0.63/0.51)/180>10^{-4}$. All other estimates are unchanged. Consequently the columns for the original nonmoderate primes together with any external primes of combined product within the bound remain independent after the deletions. External here means outside the original $d$.

Apply §2 to the retained vertices, promoting a surviving prime if necessary. Use every original nonvertex prime except the promoted one and include all external primes from $A\cup S$. The operator on this projected level is nonzero in the sign test. The proof is purely algebraic and permits extra multipliers from deleted primes. The resulting $M$ is fixed before choosing the external primes, has at most $k+1\le\sqrt L$ factors and contains only primes larger than $\exp(c\sqrt L)$. At any of the claimed levels the multipliers inserted by projection to $M$, together with $S$, form a subset of those just used. Indeed omitted vertices cannot be added or occur in $S$ because they are too large. Removal of multiplier factors preserves nonvanishing, since extra commuting differences preserve identical vanishing. Lifting from $M$ proves the assertion.

## Interpretation

For any fixed coefficient pair in an all-index transfer here, its finitely many possible missing sets fit eventually, for instance with half the exponent budget reserved for added primes. Thus a typical odd support tolerates deletion of a growing number of prime factors regardless of their sizes, uniformly in the remaining exponents and the power of two. The project's [All supports](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/all-supports.md) has broader coefficient coverage, a quantitative saving and a much larger budget for changes measured by product. Its stated distance bound does not directly allow deleting an arbitrarily large prime. Neither result controls all sparse supports.
