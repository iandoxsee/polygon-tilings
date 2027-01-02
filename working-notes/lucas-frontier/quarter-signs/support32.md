# Every real quadratic split needs two primitive primes above 30

[Integral partition and large-index estimates](blocks31.md) · [New norm inequality](audit32.md) · [Exact calculation](support32.py) · [Lean separation](Recovery31.lean)

**Theorem on paper with an integer computation.** Let $P,Q$ be admissible, $\Delta=P^2-4Q>0$ and $n>30$. Put $D=Q$ if $Q>0$, $D=Q\Delta$ if $Q<0$, and let $f$ be the conductor of the primitive quadratic character of $D$ (one for a positive square). Suppose
$$
 f\mid n\quad(n\text{ odd}),\qquad\text{or}\qquad
 f\mid2n,\ f\nmid n\quad(n\text{ even}).
$$
Then at least two distinct primitive primes occur at $n$. No exponent, even or odd, is assumed. The primitive part cannot be a single prime power. This includes **all** positive square $Q$ with real roots at **every** odd $n>30$. It does not assert that both primes, or even one of them, have odd multiplicity.

## Reduction to a bounded height

We can assume $P>0$ by sign symmetry. Use $q=|Q|$, $h=P$ for positive $Q$ and $h=\sqrt\Delta$ otherwise. Then $h>2\sqrt q$ and $h^2\ge5$. Put $d=\varphi(n)/2$, $Y=h^2-3q$. By [the real layer bound](Real32.lean), $L\ge Y^d$ for the magnitude of the last factor. Put $g=\gcd(n,L)$ as usual.

For real roots there is just one active label in [the partition](blocks31.md#an-integral-partition-before-reduction). Write $C$ for either of its two classes of $\varphi(n)$ indices. Using $w=\exp(\pi i/n)$, the positive dominant root $\alpha$ and $t=\sqrt q$ or $i\sqrt q$ according to the sign of $Q$, we have
$$
 Z_C=X_C^{1/2}
 =\prod_{j\in C}\alpha|1-(t/\alpha) w^j|^2
 =\prod_{j\in C}\left(h-2\sqrt q\cos\big(\pi j/n+\delta\big)\right),
$$
where $\delta=0$ if $Q>0$ and $\pi/2$ otherwise. Indeed $\alpha+q/\alpha=h$. All factors are positive. Thus $X_C^{1/4}\le(h+2\sqrt q)^d$. As the two fourth roots multiply to $L$, each separately satisfies
$$
 X_C^{1/4}\ge \left(\frac{Y}{h+2\sqrt q}\right)^d
 > (Y/(2h))^d > (h/8)^d .
$$
If $Z_C>g^2$, its primitive part is nontrivial because $X_C=d_C T_C^4$ with $d_C\le g^4$. The separation theorem ensures different primes in the two classes.

For $n\ge2048$ use the previous real estimate (3) in [the split proof](blocks31.md#two-reconstructions-for-real-roots-with-a-split). For $31\le n<2048$, the computation checks $3^d>n$ for every index. It therefore suffices to consider $h<24$, hence $1\le P<24$, $1\le q\le144$. The two displayed lower bounds discard cases using only integer arithmetic. In particular the comparison $(Y/(2h))^d>n$ is squared before testing.

## Exact lower products

There are 3,313 remaining triples. The code assigns each $j$ by the character of the fundamental discriminant at $j$, multiplied by $(-1)^j$ at odd $n$. In particular it uses the signed fundamental discriminant even when $D$ itself has square factors. There is no factorization of the large Lucas numbers.

For a rigorous upper bound on each cosine, reduce its angle by symmetry to $\pi i/(2n)$, $0\le i\le 2n$. Put $S=10^{12}$. Round the angle down to $\lfloor3141592653589\,i/(2n)\rfloor/S$. The lower bound on $\pi$ is checked with Machin's identity and alternating series. Cosine decreases on this interval. At the smaller argument the Taylor polynomial through degree 16 bounds cosine from above by the alternating remainder. Rounding each term toward positive infinity to a multiple of $1/S$ and taking the minimum with one preserves that direction. Use integer square roots to round $h$ down and $\sqrt q$ up or down according to the cosine upper bound's sign. The product of the resulting positive lower factors is compared to $g^2$ with denominator $S^{2\varphi(n)}$. Use $g\le n$ first and compute the exact correction by the lcm quotient whenever needed. Both classes pass throughout.

The interval calculation and the character construction are outside Lean. [Orbit31](Orbit31.lean) and [Split31](Split31.lean) check the separation and extraction steps with the stated inputs. The old stronger conclusion that each modulus separately suffices for coefficient recovery still uses its large-index bound. The new [single recovery](audit32.md) works for every real-root square above 30.
