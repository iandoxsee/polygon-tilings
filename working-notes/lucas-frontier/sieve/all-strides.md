# Testing every sampling stride with the same sign space

**Research draft for independent review.** A Lucas failure has to pass a sign test. The angle in that test can move when we sample the sequence. Here we allow **every** angle. We also require many independent signs to survive after we simultaneously discard contributions from smaller conductors.

This gives a necessary condition for failure, and a sufficient test for witnesses when the condition is violated. The sign test alone says nothing when the two sign patterns already agree. The accompanying [sampling argument](stride-window.md) treats that distinction explicitly.

![Opposite endpoints sampled at several offsets](all-strides.svg)

## 1. What survives the projection

Let $N$ be odd, $G=(\mathbb Z/N)^\times/\{\pm1\}$ and $F$ a binary function on the circle of either form
$$
 I_x(z)=[\|z\|<x],\qquad I_x(z)+I_y(z),\qquad y=1/3\ \text{or}\ 1/6 .
$$
Here $\|z\|$ means distance to the nearest integer. Allow any $0\le x\le1/2$ and ignore additive constants. Require that $F$ takes both values on the units divided by $N$. Move $x$ infinitesimally inward at a grid tie. We use $N>12$.

Take $J=G$ or the kernel of reduction up to sign modulo $m$, where $N=m q^e$, $q$ an odd prime coprime to $m$ and $m\le q+1$. Write $m=1$ for unrestricted $J$. This provision allows a returning prime. Take any 2-subgroup $D$ of $G$. For each prime power $p^a\parallel N$ we may choose any of the odd primes $r\mid\varphi(p^a)$. Each choice specifies the subgroup of order $r$ acting only at that prime power. Make $k$ distinct choices of pairs $(p,r)$. Pick any generator $h_j$ of each specified subgroup. Write $T_h f(z)=f(hz)$ on the unit grid. Define
$$
 H=\left(\sum_{a\in D}T_a\right)\prod_{j=1}^k(1+T_{h_j})F,\qquad
 W=\langle T_i(1+T_b)H:i\in G,\ b\in J\rangle_{\mathbb F_2},\qquad
 d=|D|2^k .
$$
Then for all sufficiently large $N$ we have
$$
 \dim W\gg\sqrt N\quad(d,\omega(N)\text{ bounded}),\qquad
 \dim W\ge N^{1/2-o(1)}
 \quad\left(d\le(\log\log\log N)^{1/4}\right).                 \tag{1}
$$
The second assertion has **no restriction on the number of prime factors of $N$**. Its bound on the size of the chosen filter matters. The first constant depends only on the two bounds. Neither estimate depends on how fast the angle moves or how close it gets to a rational number.

In particular take $D=1,k=0$ to get a bound at every large odd conductor. For the special choice of all repeated primes, [another argument](every-repeat.md) removes the size condition on the filter count when $D$ is trivial. With bounded $\omega(N)$ we can simultaneously require full conductor at every repeated prime by choosing $(p,p)$ for each $p^2\mid N$. At a prime occurring just once we can require nontrivial action at that prime if $p-1$ has an odd prime divisor. With sufficiently few filters we can require full order on **every local odd part** by selecting all pairs. This last statement charges one filter for each distinct local prime divisor, even when the same odd prime occurs at several places.

The proof extends [projected rank](projected-rank.md). The two new difficulties are a coincidence between opposite endpoints and an odd-order multiplier of unbounded order. We address them by Fourier evaluation on a small additive grid and freedom to choose generators of the local subgroups.

## 2. Making the multipliers distinguishable

Write $A$ for the set of multipliers in $H$. Its $d$ members are distinct by the direct product decomposition into local components, then into primary parts. Folding by sign cannot identify different odd-order components. We may change each generator freely. Indeed $1+T_{h^j}$ is a multiple of $1+T_h$ and conversely when both generate the same group. All operators commute, and the space includes all translates.

For the second assertion start with $M_0=\exp((\log\log N)^{1/4})$. For the first take a sufficiently large constant depending on the two bounds. Set
$$
 M_*=M_0^{(1000d)^{2d^2+1}},\qquad L=M_*^{500d}.
$$
In the growing regime $\log M_*\le(\log\log N)^{1/4+o(1)}$, so $L^{O(d^2)}=(\log N)^{o(1)}$. In the bounded regime all these quantities are bounded.

For all ratios $a/b$ from $A$, including either choice of sign, arrange
$$
 l(a/b)\equiv c\bmod N,\quad 1\le l\le L,\quad |c|\le L
 \quad\Longrightarrow\quad |c|=l.                         \tag{2}
$$
Choose generators of orders $r>L^6$ independently and uniformly. For a ratio using one such generator nontrivially, condition on the others. There are $r-1$ distinct choices even up to sign, while a fixed congruence has at most $2l$ solutions allowing both signs. The probability of any such relation is $O(d^2 L^3/(L^6-1))<1$. For the remaining ratios raise the congruence to $E=2|D|\prod_{j:r_j\le L^6}r_j$. Both integer powers are below $N$, as $E\log L=o(\log N)$, and the ratio disappears. This proves (2).

## 3. Very short intervals

Use the center $h/s=0$ or $1/2$ nearest $x$ in the single case, and $h/s=y$ otherwise, in lowest terms. Put $K'=sN|x-h/s|$. Suppose $K'\le s\sqrt N/(1000d)$. Up to a constant the support consists of the folded units $j$ in the one-sided interval between these endpoints, with $0<j<N/2$. It is nonempty. Label its members by the distinct integers $v=|sj-hN|\le K'$. They need not be units.

An intersection of two distinct translates gives $(a/b)v\equiv\pm v'\pmod N$. Equality $v=v'$ is impossible because then the original folded unit is the same and hence so are the multipliers. Thus there are no intersections for $K'\le L$. The same holds for $K'\le\exp(4w)$, $w=\omega(N)$. Indeed we need only consider $w>\log M_0$. Modulo the product of the prime powers with **no** selected pair, the ratio has exponent dividing $2|D|$. This product is at least $(w-k)!>\exp(8dw)$ for large $N$ in the growing regime, since $\log w\ge(\log\log\log N)/4$ there. For bounded $w$ enlarge $M_0$ at the outset. Powering would force equality.

Otherwise elementary inclusion-exclusion gives support size $\gg K'\varphi(N)/N$, with error $O(2^w)$ absorbed since $\varphi(N)/N\ge 2^{-w}$. For each ratio and sign all hit pairs lie on one line through the origin, by the determinant bound $2K'^2<N$. Any two different pairs have maximum coordinate difference greater than $L$, since (2) applied to their difference would give slope one. There are at most $1+K'/L$ hits. The pairwise losses are negligible compared with the total size, using $\varphi(N)/N\gg1/\log\log N$ in the growing regime and enlarging $M_0$ in the bounded regime. Hence $H$ up to a constant has nonempty support of size at most $dK'<|J|$, since $|J|\ge\sqrt N/5$ for large $N$ by the local unit order or the totient bound. Some $J$-difference is nonzero. Its translates cover $G$, so a basis must cover $G$ with at most $2dK'$ entries per basis vector. This gives (1).

## 4. Shifts for the remaining intervals

Starting at $M=M_0$, list the additive orders of $a/b\pm1\bmod N$ for all pairs and also the integer $m$. While any listed value lies in $(M,M^{1000d}]$, replace $M$ by $M^{1000d}$. Thus $M\le M_*$. Group two elements together when one of the two orders is at most $M$. This is transitive since the product has difference from the appropriate sign of order at most $M^2$ and the intervening range is empty. Orient signs relative to a representative $b$ of each class, taking $1$ for the identity class. Thus
$$
                    a=b+(N/g)u_a\pmod N,\qquad g\mid N,\quad g\le M^d
$$
by taking the lcm of the needed orders. The offsets are distinct modulo $g$ within each class.

Take $R$ to be $g$ times the product of the primes up to $2^{d+1}$, times $m$ if $m\le M$. Then $R\le M^{d+2}$. Use shifts
$$
 R,\quad k_b R/b\ (b\ne1),\quad k_* Rm\ (m>M),
 \qquad 1\le k_b,k_*\le M .
$$
Call $z$ good if $|lz|_N>K=M^{20d+100}$ for $1\le l\le K$, using least absolute residue. Every member outside the identity class and its inverse is good by (2) and the gap in the list. Choose the multipliers so every nonempty subset sum **excluding** the first shift is good. At each step a previous subset sum forbids at most one multiplier. Two bad choices would give, on clearing their two testing integers and subtracting,
$$
 l z_0\equiv c\bmod N,\quad 1\le l\le K^2 MR,\quad |c|\le 2K^2
$$
for $z_0=b^{-1}$ or $m$. In the first case (2) contradicts the order gap. In the second, $m>M^{1000d}$ but $lm\le 2K^2MR\sqrt N=o(N)$. There are fewer than $M-1$ previous sums.

Put $B=\lfloor\sqrt N/(10^6dR)\rfloor$. For good $z$, at most $B/M^{d+5}$ integers in any interval of length $2B$ have their product with $z$ in a given interval of length $10MRB$ modulo $N$. Indeed otherwise two hits have gap $l\le4M^{d+5}$, giving a step $K<|lz|_N\le10MRB$. Each progression modulo $l$ makes $O(1+MRB^2/N)=O(M)$ turns, giving a total $O(M^{d+6}(1+MRB/K))$ hits, smaller than claimed. Throughout, estimates requiring $M$ large are enforced by the initial choice in the bounded regime.


## 5. Why the opposite endpoints cannot hide every crossing

Take unit rows $B<i\le2B$. Difference the row $H(iX/N)$ in the column variable $X$ by all shifts of §4, keeping only columns where all corners are units. Each column as a function of $i$ is in $W$ since we can pair corners across a shift divisible by $m$. Each row has weight $O(d2^{d+1}MRB)$. Indeed for class $b$ difference first across its own shift. Its effect on that circle argument is $ik_bR/N$ modulo one, using $g\mid R$ and $k_1=1$. Only crossings of at most four endpoints contribute.

Consider first the identity class at the base corner and its first shift. Write $Y=iX\bmod N$. Require $Y\equiv1\bmod g$, so its offsets on the circle are exactly $u_a/g$. Over the algebraic closure of the binary field the polynomial
$$
                      U(Z)=\sum_{a\text{ in identity class}}Z^{u_a}
$$
is nonzero at **some** primitive $g$th root. Project the offsets to each $p^f\parallel g$, with $p^e\parallel N$. They omit at least one digit in each fiber over reduction modulo $p^{f-1}$.

* For $f=e=1$ this follows because $1+(N/g)u_a$ must be a unit.
* For $f=e\ge2$, fixing the offset modulo $p^{e-1}$ fixes the prime-to-$p$ part of the multiplier since the reduction kernel has order $p$. Its $p$-part has at most two options, identity and the chosen local generator of order $p$. Sign does not change this part.
* For $f<e$ the multiplier is already one modulo $p$, so again there are at most two possibilities at this prime.

Evaluation on the primitive $p^f$th roots has kernel the polynomials of degree below $p^f$ divisible by $\sum_{j=0}^{p-1} Z^{j p^{f-1}}$, since $p$ is odd. Their coefficients are constant along every such fiber. Hence evaluation is injective on vectors supported on the projected set. By Chinese remaindering, evaluation at primitive $g$th roots is the tensor product of these maps up to permutation. It is injective on the Cartesian product of the projected sets, hence on our nonempty support. For $g=1$ use $U=1$.

Put $\delta=iR/N$ and consider
$$
 C_t(Z)=\sum_{l\bmod g}\big(F(t+l/g)+F(t+l/g+\delta)\big)Z^l .
$$
Take $t$ near $a_0-\delta/2$, where $a_0=x$ in the single case and $a_0=y$ in the double case. We can find an interval of length $\gg RB/N$ on which $C_t$ is fixed and nonzero at **every** primitive root, after at most one deletion of a short interval of rows.

1. For the single cutoff cross $x$ at $l=0$. At most one other offset can cross $-x$ since $g\delta=o(1)$. It cannot be zero by the long-interval assumption. The polynomial is a monomial or $1+Z^k$ with $k\ne0\bmod g$. Choose a longest subinterval between changes.
2. For two cutoffs and $3\nmid g$, the reference endpoints are separated modulo $1/g$ by at least $1/(3g)$. At most one of $\pm x$ can occur near $y$ on this grid, since otherwise $2y$ would be within $2\delta$ of the grid. That crossing has nonzero offset by the long-interval assumption and $0\le x\le1/2$. Again take a longest subinterval.
3. For $3\mid g$, the reference endpoints appear together at $0,b=-2yg\bmod g$, with $b\ne0$. Write $x=y+k/g+\eta$ with $|\eta|$ minimal modulo $1/g$. Its reflection appears at offset $b-k$ with error $-\eta$. Delete rows satisfying $\big||\eta|-\delta/2\big|\le RB/(100N)$, a range of length at most $0.04B$, and keep a remaining interval of length at least $B/3$. For $|t+\delta/2-y|<RB/(400N)$ either both additional crossings occur or neither does. Thus the polynomial modulo $Z^g-1$ is
$$
                  1+Z^b\quad\text{or}\quad
       1+Z^b+Z^k+Z^{b-k}=(1+Z^k)(1+Z^{b-k}).
$$
In the second alternative $k\ne0,b$ by the long-interval assumption and the distance from $x$ to $-y$ on the circle. Both factors survive at primitive roots. Allowing just one extra crossing here would be unsafe since $1+Z^b+Z^{2b}$ vanishes at every primitive root. Constant cutoffs at the endpoints $0,1/2$ can be omitted on units.

Consequently $U(Z^{-1})C_t(Z)$ is nonzero modulo $Z^g-1$. A nonzero coefficient gives an offset $l$ such that taking $Y/N=t+l/g$ makes the base identity-class difference one. This is the reason to use primitive additive frequencies. We never need to distinguish coincident jumps one by one.

## 6. Retaining unit corners and counting columns

There are $\gg B/M$ unit rows in the retained interval. Keep a common $l$ by pigeonhole, losing at most $g$. For each row restrict $Y$ to an interval of length $cB$ inside the indicated strip for a small absolute $c>0$, using lifts within $3RB$ of $e_0=\lfloor N(a_0+l/g)\rfloor$. Require $Y\equiv1\bmod g$ and all corners units. There are $\gg B/(gM)$ candidates per row. Indeed primes dividing $g$ are harmless, the other primes up to $2^{d+1}$ forbid only one residue apiece, and larger ones forbid at most $2^{d+1}$ residues. Putting $u=2^{d+1}$, primes through $2u$ cost at most $\exp(O(u\log(2u)))$ in reciprocal density and those above cost $\exp(O(u\sum_{p\mid N}1/p))$. The sum is $O(1+\log\log\log N)$ by Mertens' bound up to $\log N$ and the trivial count beyond. These costs are $M^{o(1)}$ in the growing regime and bounded in the fixed regime. The inclusion-exclusion error $(1+u)^{\omega(N)}=N^{o(1)}$ is negligible by $\omega(N)=O(\log N/\log\log N)$.

For a translated identity-class pair indexed by a nonempty sum $z$ of the other shifts, interference requires $iz$ within $O(RB)$ of a difference of endpoints times $N$ plus a multiple of $N/g$. All shifts are multiples of $g$. By §4 discard at most $O(g d2^{d+1})B/M^{d+5}$ rows, negligible even after choosing $l$. For every other class difference first in its own direction. With the row fixed, each pair forces $aY$ into an interval of length at most $10MRB$ for some endpoint, with $a$ good. This costs $O(d2^{d+1})B/M^{d+5}$ candidates per row. Thus there are $\gg B^2/M^{2d+2}$ surviving incidences.

Finally each column's selected hits lie in the box $B<i\le2B$, $|Y-e_0|\le 4RB$. Put $B'=4RB$. Since $8(B')^2<N$, the [column count](projected-rank.md#5-counting-columns-at-a-composite-modulus) applies using the larger box. Differences of hits are collinear and $t+1$ hits force $hX\equiv r\bmod N$ with $1\le h\le B'/t$, $|r|\le4B'/t$. The $\gcd(h,N)$ possible lifts are compensated by the same divisibility requirement on $r$. Columns with multiplicity above $M^{10d+20}$ thus cost $O((B')^2/M^{10d+20})$ hits. The remaining occupied columns number at least $B^2/M^{O(d)}$. A row basis covers them, giving rank at least $\sqrt N/M^{O(d)}$ and proving (1).

This is a paper argument. The earlier [Lean check](CompositeLine.lean) covers parts of the column count. Run `python3 -B audit_all_strides.py` for [finite diagnostics](audit_all_strides.py) on digit sets, endpoint identities and generator changes. Some small ranks vanish. Ian Doxsee used Astra 6.3 extensively in this work.

