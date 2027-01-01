# One infinite prime set for all sequences, with a sequence-dependent initial exception

[Input on one moving prime](../sieve/moving-prime.md) · [Finite local extension](add-prime.md) · [Free prime and fixed support](../sieve/free-prime.md)

**Corollary of the repository's moving-prime draft.** We may choose a single increasing sequence of odd primes $\mathcal P$ with these properties.

* For **each** eligible Lucas sequence, there are only finitely many failures among all indices with odd prime factors in $\mathcal P$. The exponents, including the exponent of 2, are unrestricted. The sequence of primes can be chosen before knowing the coefficients.
* For any prescribed finite family of eligible sequences we can make every such index containing at least one chosen prime work for the whole family from the start.
* We can require the $j$th prime to lie in any prescribed reduced progression, even chosen after the previous primes. Thus $\mathcal P$ may visit every reduced progression infinitely often.

There is also a version without arbitrary progression requirements giving
$$
       \#(\mathcal P\cap[1,X])\ \ge\
           (1-o(1))\frac{\log\log X}{\log\log\log X}.
$$
This version still visits every reduced progression infinitely often. These sets may be very sparse. This is a restricted form of the eventual witness assertion, with an infinite complement of allowed primes still to address.

## 1. Induction

Use [One moving prime, all exponents](../sieve/moving-prime.md) with $A=1$ and $\epsilon=0.01$. Its exceptional set of primes has count $O(X^{100/161+0.01})$ up to $X$. At every good prime $p$ all indices $p^a M$ work simultaneously for $a\ge1$, $(p,M)=1$,
$$
       \operatorname{rad}(M)\le\exp(c\log p/\log\log p),\qquad
       |P|,|Q|\le\log p.
$$
Choose successive good primes $p_j$ large enough that $\log p_j$ covers the initial finite family and
$$
            2\prod_{i<j}p_i\le\exp(c\log p_j/\log\log p_j).
$$
There are arbitrarily large choices in each reduced progression by the prime number theorem for that fixed progression. For any index containing a selected prime use its largest odd prime $p_j$. The remaining radical is within the budget, independently of **all** exponents. For any other fixed sequence, failures only remain on the support comprising 2 and a finite initial segment. Their finiteness follows from [fixed-support finiteness](../sieve/free-prime.md), or directly from the [three-trace bound](../sieve/trace-height.md) with bounded radical.

The inductive choices can also carry local certificates from [Adding a prime](add-prime.md) on any finite list of eligible nonreal problems specified at each stage. First refine the progression for those certificates, then choose a good prime in it. The unlimited powers conclusion uses the earlier counting input. The explicit sign certificates use only the finite list.

## 2. Quantitative choice

Put $Y_j=j!\log^{2j}(j+2)$ and for $j$ sufficiently large take one good prime in $[e^{Y_j},2e^{Y_j}]$. Indeed $Y_j/Y_{j-1}\ge j\log^2(j+2)$, so the log of the previous support including 2 is $O(Y_{j-1})=o(Y_j/\log Y_j)$, since $\log Y_j\sim j\log j$. The required inequality therefore holds uniformly regardless of previous choices. The prime number theorem in this interval dominates the exceptional bound. Starting sufficiently late handles the finite family.

To visit every reduced progression, enumerate them. Assign each a disjoint infinite set of positions, for instance by the valuation of 2 in $j$. In a position assigned to one progression use it if there is a good prime there, and otherwise take any good prime in the interval. For each fixed progression only finitely many assigned positions can need the fallback. Finally inverting $\log Y_j\sim j\log j$ gives the displayed lower estimate. This rate is for this particular construction.

## Scope

The prime-set conclusions above use the full quantifier order of the cited moving-prime estimate. The proof makes no inference from separate bounds for individual $M$. It also does not give effective values for the first good prime. The general question requires eliminating the restriction on the prime set.
