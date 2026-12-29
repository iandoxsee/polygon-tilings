# The orbit length can grow

**Supplement to [the orbit argument](small-orbits.md), draft for review.** Keep its notation and hypotheses, allowing the discarded subgroup to vary. Let $d$ be the final orbit size and $\lambda$ the shortest graph length. The proof still gives a witness if
$$
 d\le\frac{\log q}{100\log\log q},\qquad 2^d d^2 A=o(\lambda).
$$
No bound on the order of $2$ modulo $q$ is needed at level $m=q$. The residual requirement is that $2^j=-1$ modulo $\operatorname{odd}(q-1)/b$ for some $j$. Here $b=d$ for $q\equiv3\pmod4$ and $b=d/2$ otherwise.

## Tracking the interval lengths

For $d=1$ the constant-word argument suffices. For $d>1$ let $L$ be the length of the longest marked piece. We claim
$$
 L\ll d 2^d (A m/\lambda+A+m/q).
$$
Indeed the shifts in §3 of the orbit argument move each identity argument by $O(d A m/\lambda)$ in total. On the middle half of a longer piece there are $L/(2A)+O(1)$ candidates for each specified residue modulo $A$. Each shifted-unit restriction excludes $O(1+m/(Aq))$ candidates. At each of the other coordinates each boundary test excludes $O(1+m/\lambda)$ candidates, by (5) there with sides $m$ and $O(1+A m/\lambda)$. There are $O(d 2^d)$ tests, with absolute constants since the number of pieces is at most five. If $L$ exceeded the displayed bound by a sufficiently large factor we would obtain the vanishing word as before.

Consequently $dL=o(m)$, since $d^2 2^d=q^{o(1)}$ and $\lambda\ll\sqrt m$. The constant orbit sum vanishes. The last count in §5 now gives
$$
 L/A\ll 1+L/(Aq)+d(1+L/\lambda+L^2/(Am)).
$$
Absorbing the terms linear in $L/A$ proves $L=O(d A)=o(\lambda)$. At most $25(d-1)$ unit positions are marked, by the same rectangle argument.

## A direct middle-third contradiction

Suppose $k$ distinct units $a_i$ up to sign give a constant binary sum of the translates of the middle-third indicator $I(j)=[m/3<(j\bmod m)<2m/3]$ on the units. Assume $1\le k\le25(d-1)$. By the size bound, $(20k)^k<q$ eventually. Place the $q$ points
$$
 (t a_i^{-1}/m\bmod1)_i,\qquad 0\le t<q,
$$
in $(20k)^k$ equal boxes. Subtracting two in the same box gives a nonzero difference $t$ prime to $q$. After multiplying all the inverse labels by $t$ and choosing signs, we therefore have distinct inverse labels $1\le b_i<m/(20k)$. This preserves the relation by changing the input variable.

Subtract the constant bit. The result is supported on multiples of $q$. Its additive transform in characteristic two at each primitive $m$th root $z$ raised to the third power is
$$
 R(z)=\sum_i\frac{z^{b_i}}{1+z^{b_i}+z^{2b_i}}.
$$
Indeed the constant has zero transform there. The geometric sum of $z^{3j}$ for the middle third has numerator $z+z^2$ and denominator $1+z^3$ for either residue of $m$ modulo three. The inverse labels describe the change of variable for each multiplier.

If $m=q$ the transform is constant on all primitive roots since its input is supported only at zero. If $q^2\mid m$, then $R(z)=R(\eta z)$ for a fixed primitive $q$th root $\eta$, since $\eta z$ stays primitive and only multiples of $q$ contribute. In either case clearing denominators gives a polynomial of degree at most $4\sum b_i<\varphi(m)$ vanishing at all primitive roots. Thus the identity holds formally. The least $b_i$ occurs once, so its coefficient in the series of $R$ is one. This contradicts constancy or, in the second case, $\eta^{b_i}\ne1$.

## How restrictive is the lattice test?

For cube-full returns $A\le(q+1)^{1/3}$. Outside at most $X^{2/3+o(1)}$ primes $q\le X$, the lattice condition holds uniformly for every allowable $d$ and level. This estimate does **not** count failures of the order test.

Indeed on a dyadic segment $T\le q<2T$ exclude primes allowing a nonidentity graph point with both coordinates bounded by $2^d d^2(q+1)^{1/3}\log q=T^{1/3+o(1)}$. If the integer coordinates are $x,y$, then $q\mid x^{2d}-y^{2d}$, and this integer is nonzero since the representative is distinct from $\pm1$ modulo $q$ and the coordinates are smaller than $q$. For each pair and each $d$ it has at most $O(d)$ prime divisors in this segment by size. Counting the pairs and summing over $d$ gives the estimate. At every remaining prime the desired ratio is at most $1/\log q$.

Run `python3 -B audit_growing_orbits.py` and compare [the saved output](audit_growing_orbits.txt). This checks the middle-third formula in the binary cyclic polynomial ring by evaluating the translated interval directly. The tests do not certify the asymptotic bounds.

Ian Doxsee used Astra 6.3 extensively. This proof awaits independent review.

## An exact example independent of the asymptotic threshold

Suppose $q=751$ first divides the sequence at $H=125$. Then **every** $n=125\cdot751^a$ with $a\ge2$ has a witness, under the complex-root hypotheses of [the orbit argument](small-orbits.md). For example $(P,Q)=(1,2)$ has this rank, as one can check by the recurrence at 25 and 125 modulo 751. This sequence also falls under the earlier [finite prime test](windows.md).

![Testing opposite rows among 3,755 cutoffs](growing-orbits.svg)

Use $m=751$, $A=5$. In the group modulo signs use $D=\{1,72,73\}$, since $72^2\equiv-73$ and $72^3\equiv1$. Removing this subgroup leaves order 125 with $2^{50}\equiv-1$. Under failure equation (4) of the orbit argument therefore holds. The constant must be one. Indeed the comparison at the unit multiplier $-1$ gives $\sum Y=1$ since $-1$ is a nonsquare. Sum (4) over the group and use that both 3 and 375 are odd.

For each cutoff $K$ take the 22 orbit sums at $y=1,\ldots,22$ for the individual function $Y_K$ of [the norm calculation](old-turn.md). The cutoff is periodic modulo $5\cdot751$ since each extra period on each side adds four allowed positions per nonzero residue. The signature is a sum of at most two such functions, with zero available at $K=0$. Two of the rows must therefore be complementary. The [exhaustive check](all751.py) gives 201 distinct rows and no complementary pair. This covers all $3755^2$ ordered choices without assuming any relation between the cutoffs. Run `python3 -B all751.py` and compare [the output](all751.txt).
