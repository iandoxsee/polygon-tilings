# Can a map of large degree pay the height cost?

[Lean counting lemmas](HeightBypass.lean) · [Replay](height-bypass-checks.txt) · [Minimum scale](price-review.md)

**Barrier for a specific accounting method.** A natural way to exceed the height floor is to feed a high-degree rational function of the Lucas ratio to the three-term ABC estimate. One can even pass to a curve using the hypothetical square first. The following calculation limits both proposals when every additional contact is charged its generic height. It is a lower bound on that **budget**, never on the actual radical of a specialized point.

## Model

Write $x=\alpha/\beta$, $h=\mathrm{ht}(x)$, $t=\varphi(n)$. The distinguished targets in the $x$-line are zero, infinity and the primitive $n$th roots of unity. At a good finite prime away from the index and discriminant, contact with a primitive root means an exact-order contact. Failure of the odd-multiplicity rule makes that valuation even. Put all exceptional-place costs aside. Even let the two targets zero and infinity cost nothing.

Over characteristic zero take a smooth projective connected curve $C$ with a map $x$ to the line of degree $a$. Assume that ramification indices above the primitive targets are one or two. Allow unrestricted ramification above zero and infinity. Other ramification can be absent or charged explicitly as below. Choose any map $y$ to the line of degree $d$ as proposed ABC input. Measure leading costs in units of $h/a$, so that the proposed input height has leading term $d$. This normalization comes from the degrees of pulled-back point divisors. At a fixed curve it describes the leading terms in the height machine. No uniform estimate of the errors as the curve varies is assumed.

Charge one per distinct point over $y=0,1,\infty$, discounted to zero over the two free targets of $x$, and to half over unramified primitive targets. A double point absorbs the parity, since $2v$ even does not force $v$ even. The rule allows an optimistic half price even if the arithmetic field extension would spoil an argument at some places. Let $r$ denote total ramification of $x$ outside the distinguished targets. For $r>0$ this model **assumes** an additional charge of at least $r$ in the same units. Such a charge is not automatic. The result for $r=0$ needs no such proviso.

## The degree cancellation

Let $z$ count the geometric points over the two free targets, $u,v$ the unramified and double points over primitive targets, $g$ the genus, and $s$ the number of distinct points above the three ABC values under $y$. Riemann–Hurwitz for the two maps gives
$$
 u+2v=at,\qquad 2g-2=v-z+r,\qquad 3d-s\le 2d+2g-2 .
$$
Even granting every possible discount, the resulting budget $B$ satisfies
$$
 B\ge s-z-u/2+r \ge d-v-u/2=d-at/2 .
$$
At the current radical coefficient, $B\le0.802d$ therefore requires $d/a\le (250/99)t$. For all allowed choices of positive $\epsilon$, the condition $B\le(0.982-18\epsilon)d$ implies $d/a<(250/9)t$. In particular an independent estimate $H\le(d/a)h+W$ for the actual setup height forces
$$
 1000b_*^{10000}<\log((250/9)t h+W).
$$
These numerical implications are checked in Lean given the displayed counts and budget. The geometric interpretation is on paper.

## Checks and consequences

* On the line with $x$ the identity and $y=x^{jn}$, $s=jn+2$. The bound is exact as a point count. For prime $n\ge31$ and $j=2$ the ideal budget ratio is $3/4+1/(4n)$, while $j=3$ already costs more than $0.802$. This allows modest amplification at the level of leading terms.
* On the smooth model of $w^2=c\Phi_n(x)$ for nonzero constant $c$ and $n>30$, $a=2$, $u=0$, $v=t$, $z=4$, $r=0$, and $g=t/2-1$. The same normalized bound holds. Thus the genus increase does not by itself buy extra room. The count holds even granting the needed point on this curve.
* For any cover with a new branch locus, removing the extra charge would leave a loss of $r$ in the bound. Likewise higher ramification over primitive targets is outside these hypotheses. Estimates that make many ordinary contacts cheaper than the generic height could bypass the calculation.

Consequently a useful change would be a stronger **arithmetic** estimate on the new contacts, or a revision of the underlying scale constraints. Raising the power or passing to the parity double cover alone cannot give unbounded amplification relative to $\varphi(n)$ in this model.

To reproduce, compile [PriceReview](PriceReview.lean) as in its note and include its output directory on LEAN_PATH. Run the same Lean and kernel replay commands with HeightBypass in place of PriceReview.
