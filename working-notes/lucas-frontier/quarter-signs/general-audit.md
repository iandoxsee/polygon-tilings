# Four approaches to Granville's question

[Guide](README.md) · [Moving and multiplier checks](general-checks.txt) · [Prime-pair checks](combined-line-checks.txt) · [Targeted checks](targeted-checks.txt)

These are research drafts for review. A witness is a prime away from $P^2-4Q$ which first divides the Lucas sequence at the given index and occurs to odd order. Assume nonzero coprime integer coefficients with nontorsion root ratio. **Both the eventual assertion for each fixed sequence and the universal assertion above 30 remain open.**

## What changed

The strongest step toward Granville here is [two moving primes](unified.md). For example, fix the sequence, let $p\le X$ run through primes and allow $q=2p+h$ to be any other prime up to $X$ with $0<|h|\le X^{0.27}$. Outside $O_{P,Q}(X^{0.983})$ exceptional choices of **$p$**, all the indices $mpq$ work at once for $\operatorname{rad}(m)\le X^{0.03}$. Insert as many powers as desired on that support. For odd $m$ the same good centers work for $mp^i$ and $mq^j$ for every $i,j\ge1$. The full result permits a growing collection of rational slopes. The bound is unconditional subject to the cited paper arguments.

The key is that the large-prime reflection preserves the product $pq$, while the degree in the two remaining terms costs only the radical of $m$ times the slopes. A possible old prime makes $m$ divide one of the slope coefficients. This links the height reduction and the congruence test even though they control different parts of the failure.

| Direction | Scope and limit |
|---|---|
| [Moving the conductor](moving.md) | Every index admits a nonzero formal vector even if divisible by 3. Requiring a fixed sequence to detect every vector passing the primitive-frequency test eventually exceeds the number of available split tests at powers of any fixed odd prime. A concrete family including nonreal roots instead gets gaps of at most 12 along specified doubling chains. |
| [Testing the actual vectors](targeted.md) | A field projection and a 2,048-term calculation give a 252-test existence proof for density one of coefficient pairs. The allowed prime set contains every prime below $2^{127}-1$ and has relative prime density above $1-2^{-124}$. The associated integers still have density zero. A separate explicit certificate works at $(56,15)$ for a prime set of density $2/3-1/131072$. |
| [Correlated prime pairs](combined-lines.md) | The fixed-sequence proof counts exceptional centers across whole families of lines. At unit slope a single progression for $p+q$ remains for certain offsets. The GRH variant removes that restriction within its window. [Adding multipliers](unified.md) needs no GRH. |
| [Cutoff at 30](line-doubling.md) | On every nondegenerate affine line of coefficients of polynomial height, a power-saving exception estimate covers every index above 30 with radical up to $B^\delta$, $\delta<1/48$, simultaneously. The stronger range $\delta<1/4$ holds off three explicit shapes. This counts exceptions among parameters of size at most $B$. |

## Checks on the reductions

* **Order and sign.** The local reduction only forces $\pm y^2$ or $\pm qy^2$. For nonreal roots we kept the sign in both local sieves. Where the height argument needs a positive square, there are at least two index primes and no return. The congruence modulo an odd index prime then fixes the sign as in [Support count §1](support-box.md). Single prime powers invoke the separate estimate. A returning prime need not have valuation one.
* **Which variable is reflected.** On the prime line we freeze the parameter modulo the small period $s$ and reflect only modulo $R$. A simultaneous change of the small residue could prove disagreement between two classes while giving no estimate in one of them. The product corner cancels inside each class. Rechecking the first and fourth factors over the algebraic closure uses their different numbers of simple nonzero roots. At equal slopes the order condition is essential.
* **Twisted score.** Even if $q$ itself returns, the extra character of $q$ has its own period $\ell$, coprime to $\ell-1$. Distinct tests in the upper half of a dyadic interval cannot share a nonzero frequency. This is why that argument tolerates a varying old prime.
* **Kummer supply.** The finite list of words is fixed before the coefficient limit. A place over the test prime chooses the ratio. Passing to a primitive field projection follows by factoring a linear functional through the square-class map, independent of whether the image of the map is the whole group. The rank obstruction concerns all admissible formal vectors. The half-dimension argument concerns a smaller set of actual vectors.
* **Moving both coefficients.** Replacing $w=n/\operatorname{rad}(n)$ by $\gcd(w,\ell-1)$ preserves one distribution. It need not preserve its correlation with the discriminant sign. The comparison at $t,-t,t^2$ keeps the original $w$. The exceptions to that comparison are covered by changing the auxiliary progression.

The five checkers were rerun with assertions. They exercise the finite identities, periods, multiplicative signs and counts. They do not certify the asymptotic inputs, which include the repository height and auxiliary-prime estimates, Weil bounds, the large sieve, Chebotarev and Linnik's theorem. The arguments have not been formally verified or externally refereed.

## Updated priorities

[Deterministic tests](detection.md) corrects the former priority here. The existing real and nonreal arguments together already give every sufficiently large prime square for each fixed pair. The finite-test limitation still matters for the method. For example a prime equal to one modulo every order in a fixed split batch kills the factor $1+[p]$ in the binary index vector. The unresolved target is a test or equivalent argument for unrestricted mixed indices, starting with two distinct odd primes.
