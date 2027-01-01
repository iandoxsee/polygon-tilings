# Every index in a growing range for almost every coefficient

[Finite checks](check_box_sieve.py) · [Run log](box-checks.txt) · [Height input](../sieve/trace-height.md) · [Other order of quantifiers](common-order-count.md)

**Research draft for review.** The starting index here is 31. The exceptional set is a set of coefficients, and a single failed index puts a pair into that set. The proof works for both signs of the discriminant and places no parity condition on the coefficients. It uses no quarter-sign theorem. The unlimited-exponent conclusions use the project's written height bound.

**Update.** [Unlimited exponents](support-box.md) removes the exponent restrictions in the first two rows below on coordinate lines. The [local tests](local-words.md) also treat infinite sets of primes.

## 1. Statement

Use integer Lucas sequences $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$, with $P,Q$ nonzero coprime and the characteristic root ratio nontorsion. A witness at $n$ is a prime outside $P^2-4Q$ first occurring at $n$ to odd multiplicity. Put $R=\operatorname{rad}(n)$.

Fix **either** coefficient with absolute value at most $B$, and vary the other in $[-B,B]$, retaining eligible pairs. For any fixed $0<\epsilon<1/4$, at most
$$
                     O_\epsilon(B^{3/4-\epsilon+o(1)})
$$
choices fail at **any** index $31\le n\le B^{1/4-\epsilon}$. The bound is uniform in the fixed coefficient, which can change with $B$.

There are also infinite sets of indices with a common exceptional set. In each line below require $n>30$. In the first two lines $\delta$ is a fixed positive constant and $k$ is fixed. In the third $0<c<1/2$.

| Indices tested together | Upper bound on exceptional choices |
|---|---:|
| $R\le B^\delta$, all prime exponents at most a fixed constant except possibly one arbitrary exponent, $\delta<1/4$ | $B^{1/2+2\delta+o(1)}$ |
| $R\le B^\delta$, at most $k$ unrestricted exponents, the others bounded as detailed below, $\delta<\min(1/4,1/(2k+2))$ | $B^{1/2+(k+1)\delta+o(1)}$ |
| $R\le\exp(c\sqrt{\log B\log\log B})$, **all exponents unrestricted** | $B^{1/2+2c^2+o(1)}$ |

**Qualification on the bounded exponents.** More generally in the first two rows the product of the numbers of choices for the other exponents must be $B^{o(1)}$. This always holds for a fixed bound, or for a fixed number of prime factors and any fixed polylogarithmic bound $(\log B)^A$. In particular the first row includes every $2^a p^b$ with $2p\le B^\delta$ and one exponent bounded as specified. The second includes every support of at most $k$ primes with all exponents unrestricted. For example all $p^a q^b$ with $pq\le B^{1/6-\epsilon}$ are tested together.

The same bounds multiplied by $O(B)$ apply to the whole signed box. On every line the number of eligible choices is $B^{1-o(1)}$ or greater by elementary coprime counting (exclude the finitely many torsion parameters). Hence each of the exceptional proportions tends to zero. This assertion does not give a threshold for a single prescribed pair. The pair could remain exceptional in every larger box.

## 2. A necessary square identity

Put $C_n=\Phi_n(\alpha,\beta)$ with $\Phi_n$ homogeneous and $\alpha,\beta$ the two roots. For $n>2$ this is a nonzero integer. If there is no witness then
$$
                 C_n=d y^2,\qquad d\in\{\pm e:e\mid R\}.              \tag{1}
$$
Indeed a prime $l\mid C_n$ cannot divide $Q$, by reduction to roots $P,0$. If $l\nmid n$, reduction of $\Phi_n$ forces the ratio to have order exactly $n$, hence the discriminant is nonzero modulo $l$ and the prime first occurs at $n$. Its valuation is that of $U_n$ because all lower cyclotomic factors are units at $l$. Thus its exponent is even in a failure. This proves (1) including the possible negative sign for nonreal roots. No classification of returning primes is needed.

Write $w=n/R$. Comparing orders of roots of unity gives
$$
               \Phi_n(X)=\Phi_R(X^w),\qquad \varphi(n)=w\varphi(R).
$$
Indeed an element whose $w$th power has order $R$ has order $n$, since each prime of $w$ divides $R$. The key point below is to keep the **degree cost** near $R$ even for very large $w$.

## 3. The local test on either coefficient line

Take an odd prime $l\nmid R$ missing the fixed coefficient. Write $\chi$ for its quadratic character, with value zero at zero. Test (1) modulo $l$ on the split-root pairs. If $z=\alpha/\beta\in\mathbb F_l^\times$ and $z\ne\pm1$, then
$$
          P=\beta(1+z),\quad Q=\beta^2 z,\quad
          C_n=\beta^{\varphi(n)}\Phi_R(z^w).
$$
The first factor in $C_n$ is a square. It suffices to use a single coset of squares $z=u x^2$, $x\in\mathbb F_l^\times$. For fixed $P$ choose $u=1$ and set $Q=P^2z/(1+z)^2$. For fixed $Q$ choose $u=Q$ so $\beta^2=Q/z$ is soluble and choose either root. In either direction at most two different ratios produce any given pair, since the roots determine the ratio up to inversion.

Let $g=\gcd(2w,l-1)$. As $x$ varies, $x^{2w}$ has the same multiset of values as $x^g$. Thus the sum of the signs $\chi(d\Phi_R(z^w))$, counting $x$, has absolute value at most
$$
                  (g\varphi(R)-1)\sqrt l+1
$$
by the Weil bound applied to $d\Phi_R(u^w X^g)$ and deletion of zero. The polynomial is squarefree since $l\nmid Rg$ and its roots are nonzero. At most $g\varphi(R)$ values give zero. Consequently if $gR\le\sqrt l/10$, at least $l/3$ values of $x$ give a negative sign for all sufficiently large $l$, even after removing $z=\pm1$. Each ratio has two preimages $x$ and each pair at most two ratios. Thus at least $l/12$ residue classes of the varying coefficient are impossible for (1) with this $d$.

## 4. Enough small degrees, uniformly in the exponents

Take $R\le B^{1/4-\epsilon}$, $T=\sqrt B/2$, and primes $T<l\le2T$. The primes of $R$ are below the interval for large $B$ and the fixed coefficient costs $O(1)$ primes. We claim that for all but a vanishing fraction of this interval $g\le B^{\epsilon/2}$, uniformly in $w$ supported on $R$.

Average $\log g$ by summing $\log s$ for prime powers $s^j\mid l-1$ with $s\mid2R$. Below or at $T^{1/2}$ the Brun–Titchmarsh inequality and the prime number theorem bound the average by
$$
     O\left(\sum_{s\mid2R,\ s\ \mathrm{prime}}\frac{\log s}{s}\right)
                       =O(\log\log B).
$$
Here $\sum_{j\ge1}1/\varphi(s^j)=s/(s-1)^2$. For the final estimate split at $\log B$, use the prime harmonic estimate with log weights below it and $\sum_{s\mid2R}\log s\le\log(2R)$ over primes above it. For each $s$, all the larger powers together contribute at most $O(\log T)$ per prime $l$ in the progression for the first power exceeding $T^{1/2}$. That progression has $O(\sqrt T)$ integers. There are $O(\log B)$ possible $s$, so their aggregate contribution to the average is $o(1)$. Markov's inequality proves the claim.

For the remaining $\gg\sqrt B/\log B$ primes, $gR\le B^{1/4-\epsilon/2}$ meets §3. For fixed $n,d$, let $\mathcal A$ be the surviving integers on one coefficient line. At each such prime their residue set has size at most $11l/12$. With $e(x)=\exp(2\pi i x)$, Cauchy–Schwarz and orthogonality give
$$
 \sum_{a=1}^{l-1}\left|\sum_{v\in\mathcal A}e(av/l)\right|^2
                         \ge |\mathcal A|^2/11.
$$
All reduced fractions $a/l$ are $1/(4T^2)$-separated on the circle. The classical additive large sieve bounds the sum of the left sides by $(2\lfloor B\rfloor+1+4T^2)|\mathcal A|$. Therefore $|\mathcal A|\ll\sqrt B\log B$. The $2^{1+\omega(R)}$ signed twists in (1) cost $B^{o(1)}$. This proves a bound $B^{1/2+o(1)}$ per index **uniformly in $n$ at the indicated radical size**. Summing over the finite interval proves the first assertion without a height theorem.

## 5. From one index to unlimited powers

For (1) to come from a failed witness with $n>30$, the [three-trace height estimate](../sieve/trace-height.md) gives
$$
                  \log n\ll R\log(2RB)
$$
uniformly over the box. Its hypothesis $\varphi(n)\ge6$ holds. Hence each exponent in a possible exception has $O(R\log B)$ choices, with an absolute implied constant. This is a **necessary bound on failed indices**. All larger exponents already work under that input.

For $R\le B^\delta$, choosing up to $k$ places for the unrestricted exponents costs $B^{o(1)}$ for fixed $k$. Their values cost $B^{k\delta+o(1)}$. The other exponents cost the assumed $B^{o(1)}$ choices. There are at most $B^\delta$ radicals. Multiplying by the single-index estimate proves the first two table bounds.

Finally put $U=\exp(c\sqrt{\log B\log\log B})$. For every $R\le U$,
$$
 \log\big((C U\log B)^{\omega(R)}\big)
       \le(1+o(1))\frac{(\log U)^2}{\log\log U}
       =(2c^2+o(1))\log B.
$$
Here $\omega(R)\le(1+o(1))\log U/\log\log U$ follows already from $\omega(R)!\le U$. The $U$ possible radicals cost $B^{o(1)}$. This proves the final assertion, including supports with a growing number of primes and no exponent restrictions at all.

## 6. Linear coefficient families and a deliberate quarter-test miss

For fixed $A>0$ let $P=aX+b,Q=cX+d$ have integer coefficients of size at most $B^A$ with $ad-bc\ne0$. The first, finite-interval bound of §1 holds for **all these lines uniformly**, counting eligible $X\in[-B,B]$. The exceptional set may depend on the line. If $ad-bc=0$ there are at most two eligible parameter values on a nonconstant line, by coprimality.

To see this put $G_n(X)=C_n(aX+b,cX+d)$. The polynomial is a product over inverse pairs of primitive $n$th roots $z$ of
$$
                  (aX+b)^2-\lambda(cX+d),\qquad \lambda=2+z+z^{-1}.
$$
These trace values are distinct and irrational for $n>30$ since their degree is $\varphi(n)/2$. Two factors cannot have a common root since that would force $P=Q=0$. When $a=0$ all factors are linear. Otherwise the discriminant of a factor is
$$
                    \lambda\big(c^2\lambda+4a(ad-bc)\big),
$$
nonzero by irrationality when $c\ne0$, and by the determinant when $c=0$. Thus $G_n$ is squarefree of positive degree at most $n$ over the rationals. Its coefficients are integers by symmetry. Its coefficient one-norm is at most $(C B^{2A})^n$ by the product formula, since $0<\lambda<4$. Hadamard's inequality on the Sylvester matrix gives
$$
                \log |\operatorname{Res}(G_n,G_n')|\ll_A n^2\log B
$$
in the indicated range. Thus at most $O_A(n^2)=o(\sqrt B/\log B)$ primes of §4 divide the resultant. At the others the Weil bound applied directly to any signed twist of $G_n$ from (1) excludes at least a third of the residues, since $n=o(\sqrt l)$. The same large sieve and union over indices and twists prove the bound.

**Application.** Take $Q=s$ an odd prime and $P=4(s+1)$. For **all but a vanishing fraction of primes $s\le B$**, every index $31\le n\le B^{1/4-\epsilon}$ has a witness, and for at least one odd prime index in this range the quarter test vanishes identically. Indeed the above bound for exceptional integers is negligible even among primes. All these pairs are eligible with positive discriminant.

For any prime $q\ge31$ dividing $s-1$ the missing multiplier $s$ acts identically at level $q$. This kills the quarter test there. Almost every prime $s$ has at least one such $q\le B^{1/4-\epsilon}$. Indeed for any fixed finite set of primes $q\ge31$, the limiting fraction avoiding all of them is $\prod_q(1-1/(q-1))$ by CRT and the prime number theorem in fixed progressions. This product can be made arbitrarily small before taking $B$ to infinity. This proves both conclusions together. The polynomial argument here uses the index bound, with no unlimited-exponent claim for this moving pair.

## 7. Checks and limits

Run `python3 check_box_sieve.py` in this directory with assertions enabled. The checker constructs the homogeneous factor through the Lucas recurrence, removes the discriminant and every earlier term directly, and compares the remaining part. It separately builds the univariate polynomial by exact division modulo each test prime. Huge exponents enter only through modular powers in the sign checks. The linear family check constructs the real cyclotomic polynomial by the trace recurrence and compares its product with the Lucas calculation. The [log](box-checks.txt) records 10,452 index-part checks, 702 character and zero bounds, 5,508 coefficient identities and 3,360 linear-family identities. These verify examples of the reductions. The asymptotic estimates are paper arguments.

The exceptional sets can contain any particular prescribed sequence at every scale. Neither this argument nor the companion [composite-order result](rough-order.md) excludes an isolated counterexample above 30.
