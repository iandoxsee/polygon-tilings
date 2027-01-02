# One integer test from the exact square equation

[Layer reduction](audit27.md) · [Half ideal](margin33.md) · [Code](probe33.py) · [Lean implications](Budget33.lean)

For any admissible integer pair and $n>30$ write $s=2+\zeta_n+\zeta_n^{-1}$, $K=\mathbb Q(s)$ and $F(X,Y)=N_{K/\mathbb Q}(X-sY)$. Let $L=|F(P^2,Q)|$, $g=\gcd(n,L)$ and $T=L/g$. Thus $T$ retains exactly the primitive prime powers. Every prime in $T$ misses $2nPQ$ by the layer theorem and the recurrence (primes dividing $P$ already occur at index two).

For any positive integer $j$, put
$$
 B=8nj,\quad N=F(1,-B),\quad D=Q+BP^2.
$$
Here $N>1$ depends only on the index and the test number. **If the Jacobi symbol $(D/N)$ is $-1$, a primitive prime occurs to odd multiplicity.** The test requires no factorization of $U_n$ or of $N$. It also works for negative discriminant and for the prime correction. The precise paper identity is
$$
                         (D/N)=(DQ/T).
$$

## Reciprocity proof

Write $h=1+Bs$, $A=P^2-sQ$, so $BA+Qh=D$. Since $N\equiv1\bmod B$ and $8\mid B$, ordinary reciprocity gives $(B/N)=1$. If a prime $p$ divides $D,N$, it misses $2nB$ and also $P,Q$ by coprimality and the equation for $D$. Then $F(P^2,Q)\equiv P^{2d}N\bmod p$ where $d=[K:\mathbb Q]$, so $p\mid T$. Conversely $p\mid D,T$ implies $p\nmid B$ and the same congruence gives $p\mid N$. This settles zeros.

Otherwise the ideals of $A,h$ are coprime. Apply Hilbert reciprocity to $(A,h)$ in $K$. At infinity $h>0$ at every embedding. At places over $2n$ it is a square by Hensel, including at 2 since $h\equiv1\bmod8$. At other odd places the symbol for two units is one. At a place dividing $h$, $A$ reduces to $D/B$, and at a place dividing $A$, $h$ reduces to $D/Q$. In either case the residue field is the prime field since $\mathcal O_K=\mathbb Z[s]$ and the residue of $s$ is prescribed. The odd-place Hilbert symbol is the quadratic character of the unit raised to the valuation of the other entry. Multiplying, the contributions are $(BD/N)$ and $(DQ/T)$ respectively. Their product is one, proving the formula. In particular an even valuation everywhere in $T$ would give only zero or one.

## Completeness and its limit

Put $r=\operatorname{rad}(T)$. As $j$ runs through any $r$ consecutive integers, $DQ=Q^2+8njP^2Q$ runs through every residue modulo $r$. If $T$ is nonsquare then exactly $\varphi(r)/2$ of the probes give $-1$, since on the units one odd exponent gives a nontrivial quadratic character. Conversely one such hit suffices. This is an exact reformulation. Existence of a hit for unrestricted inputs remains to be proved.

There is also a shorter conditional search bound. Let $c>1$ be the product of primes with odd exponent in $T$, $b=r/c$. On an interval of length $Y$ the sum of the symbols is
$$
 O(2^{\omega(b)}\sqrt c\log(2c)).
$$
Indeed remove primes of $b$ by inclusion-exclusion. Each divisor of $b$ specifies a progression on which the argument has invertible slope modulo $c$. After extracting its character the sum is a shifted interval sum for the primitive quadratic character modulo $c$, so Pólya–Vinogradov applies. The number of nonzero terms is $Y\varphi(r)/r+O(2^{\omega(r)})$ by the same elementary sieve. For each $\epsilon>0$ this gives a hit within $O_\epsilon(r^{1/2+\epsilon})$ steps **if $T$ is nonsquare**. The implication uses the standard subpower bounds on the divisor count and $r/\varphi(r)$.

No prescribed finite menu at a fixed $n$ works for all pairs. Take $P=1$ and $Q$ a negative multiple of $8n$ and every listed $N$. All the tests give $(B/N)=1$. One may simultaneously prescribe a primitive prime of valuation one outside this list. Pick a fresh prime $p\equiv1\bmod n$, choose a simple root of $F(1,Y)$ modulo $p$ and avoid its unique lift modulo $p^2$. CRT leaves infinitely many negative $Q$. This barrier applies even to menus of arbitrary size depending on $n$ alone.

## A probe can detect what scalar squareness at the same primes misses

For **each** $n>30$ and any additional finite list of primes, there are infinitely many real-root pairs with $g=1$ for which $F(P^2,Q)$ is a unit square locally at every prime in the list and every prime dividing a certain $N$, yet $(D/N)=-1$.

Choose a prime $\ell\equiv1\bmod n$ larger than $(4d+4)^2$ and outside the list. All conjugates $s_i$ reduce to distinct nonzero residues. Take $B=8nj\equiv-1/s_1\bmod\ell$ and choose between two consecutive lifts of $j$ modulo $\ell^2$ to ensure $\ell\parallel N$, by simplicity. Write $\chi$ for the quadratic character modulo $\ell$. Choose $t$ with
$$
                  \chi(1-s_1t)=-1,\qquad \chi(F(1,t))=1 .
$$
Indeed sum $(1-\chi(1-s_1t))(1+\chi(F(1,t)))$ over the field. The linear character sum vanishes. Weil's bound for a squarefree polynomial gives errors at most $(d-1)\sqrt\ell$ and $(d-2)\sqrt\ell+1$ for the two remaining sums, after cancelling the repeated linear factor in the product and accounting for its zero. Removing all roots and $t=0,1$ costs at most $4(d+2)$, leaving a positive sum.

Take $Q>0$ congruent to $t$ at $\ell$ and zero modulo $8n(N/\ell)$ and all additional primes. Choose $P=1+k\ell Q$ with $k$ a large positive integer. Then $F(P^2,Q)$ is positive and has all the asserted local properties, including the unit square condition modulo eight. In $(BD/N)$ every factor outside $\ell$ is a square and the factor at $\ell$ is $\chi(1-s_1t)=-1$. Thus the test really reads a single conjugate even when the product is locally square.

## Checks

[probe33.py](probe33.py) computes the signed form by Möbius division and rechecks the absolute layer using the lcm of earlier terms. For all 82,280 normalized admissible triples with $31\le n\le200$, $1\le P\le12$, $1\le |Q|\le32$, it checks reciprocity including zeros for every attempted probe, checks the first Jacobi evaluation against SymPy, and tests the exact primitive part at each hit.

| First probes allowed | Certified triples |
|---:|---:|
| 1 | 39,926 |
| 2 | 60,763 |
| 4 | 76,678 |
| 8 | 81,863 |
| 16 | 82,279 |
| 32 | 82,280 |

The script also constructs one local-square example for every index from 31 through 100. [Budget33.probe](Budget33.lean) checks the implication to the original witness predicate given oddness, multiplicativity and the transport identity. The reciprocity proof, character estimates and examples are outside Lean.
