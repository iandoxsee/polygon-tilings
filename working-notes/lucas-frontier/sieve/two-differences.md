# A second difference replaces the size gap

**Proof draft for independent review.** Write $m=Mq$ odd squarefree, $M>1$, $q$ its largest prime. Put
$$
 k=\omega(M),\qquad b=\lceil M/q\rceil,\qquad
 R=4b,\qquad D=(10R)^{4(k+R)}.
$$
We use deliberately loose constants. Let $t_q$ be the [signature period](sparse-steps.md#2-the-period-from-a-single-prime). Assume
$$
                         (q-1)/t_q>D^{52}.                    \tag{1}
$$
Take nonzero coprime $P,Q$ with $Q\equiv2\bmod4$ and $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. At every $2^c N$ with $c\ge0$ and odd $N$ of radical $m$, there is a prime outside $P^2-4Q$ first dividing the sequence there and occurring to odd valuation in either case below.

1. $q>M$, with **no further gap** and no bound on $k$.
2. $q\ge m^{1/3}$, $m$ sufficiently large, $2^{k+1}\le\log m/(\log\log m)^3$, and the second test of [the growing-support argument](growing-overlap.md) holds at $v=q$.

**An extra option when $M>q$.** If $M=pB$ for some prime $p$ with $B<q$, case 2 also allows replacing $D$ in (1) by
$$
                     D_*=320^{4(k+32)} p^2 .
$$
For example, $p\le 2^k$ keeps this threshold exponential in $k$ even if $M/q$ grows. The extra residue and prime-count hypotheses in case 2 still apply. In particular the earlier test in that case already suffices eventually for any fixed positive power of $q$ symmetries. The improvement concerns the number of symmetries needed when that number is smaller.

For each fixed bound on $M/q$, the symmetry threshold in (1) is exponential in $k$. The earlier [variable difference bound](sparse-steps.md#4-varying-the-number-of-differences) with $B_0=1$ is doubly exponential. In particular $D^{52}=q^{o(1)}$ uniformly at bounded $M/q$, by $M\ge(k+1)!$ and $M=O(q)$. Thus any fixed power $q^\epsilon$ of symmetries suffices eventually in these ranges. This is a trade against the much weaker symmetry hypothesis of [the determinant argument](rotation-determinant.md). We have no lower bound of this kind on the number of symmetries for arbitrary $q$.

## 1. Why take two differences?

On $\mathbb F_q$ define the binary word
$$
           F(x)=\sum_{|j|\le K,\ j\equiv x\bmod q}[\gcd(j,M)=1]
           \pmod2,\qquad 0\le K\le(m-1)/2.
$$
**Claim.** If $F(wx)=F(x)$ for all $w$ in a subgroup $G$ of size greater than $D^{52}$, then $F$ is constant off zero. This combinatorial claim needs neither a size gap nor the extra assumptions of case 2.

Write $\Delta_s F(x)=F(x+s)+F(x)$ modulo two and $A=\Delta_M F$. The mask $[\gcd(j,M)=1]$ is periodic with period $M$. Hence $A$ comes from the two end windows of length $M$, even when those windows overlap. Split each into at most $b$ intervals of length at most $q$. For $w\in G$ put $h=wM$ and form
$$
       B=\Delta_h A,\qquad B'=\Delta_{M/w} A.
$$
Then $B(x)=B'(x/w)$ by commuting the differences and applying the symmetry. Each of these words arises from at most $R$ masked intervals. The original word $F$ can have far more layers.

![The second difference is read using ordinary positions and also after a rotation.](two-differences.svg)

We will choose $w$ so that the two descriptions of $B$ use progressions with widely separated directions. This forces one color of $B$ to be very small. In turn $A$ changes rarely along a step determined by $w$, so it too has two descriptions. Applying the same argument again gives a small color of $A$.

## 2. Describing the rarer color economically

Consider a binary sum of at most $R$ projections modulo $q$ of integer intervals of length at most $q$, each filtered by coprimality to $M$. Translations after projection are allowed. If a color occurs $a>0$ times, its indicator has an **ordinary signed sum** representation by at most $D$ arithmetic progressions, counting coefficient magnitudes. Each progression has step a divisor of $M$ and length at most $Da$.

Cut the representatives $0,\ldots,q-1$ at the ends of all intervals and at any wraps. On each of at most $4R+1$ pieces, the bits being added have the form $[\gcd(x+c_i,M)=1]$, with $c_i$ fixed. First fix the residue modulo the product $d_0$ of primes $p\mid M$ with $p\le R$, giving at most $R^k$ choices. Discard bits already zero.

For each remaining prime $p$ the coordinate $x\bmod p$ either takes one of at most $R$ forbidden residues or is **neutral**, meaning outside that list. A neutral residue exists because $p>R$. Each surviving bit is a product over these primes of $1-[x\equiv-c_i\bmod p]$. For bits $u_i$ the odd-parity indicator is
$$
                    \frac{1-\prod_i(1-2u_i)}2 .
$$
The other color uses its complement. Expand the formula over the integers, combining equal conditions, deleting incompatibilities and using idempotence. The sum of coefficient magnitudes is at most $2\cdot 3^R(R+1)^k$ per piece and small-prime choice. Indeed each product of bits excludes at most $R$ residues at each prime. Thus even after multiplying by $(4R+1)R^k$ the bound is below $D$. Each term specifies one congruence modulo a divisor $d$ of $M$ including $d_0$.

To bound the length of a surviving term, let $S$ be the large primes specified in it. Regard the formula as a function on all possible coordinate choices, independently of which are seen on the piece. The coefficient of this term is the alternating sum of the indicator evaluated with the designated residues on subsets of $S$ and all other large coordinates neutral. This follows by ordinary inclusion-exclusion, since a monomial survives at such an evaluation precisely when its requirements are included and match. Therefore some such evaluation has the requested color.

Let $L$ be the length of the piece. The chosen evaluation fixes a single class modulo $d'\mid d$ and excludes at most $R$ classes at each remaining prime. By CRT and inclusion-exclusion its count is at least
$$
               \frac{L}{d'}(R+1)^{-k}-(R+1)^k ,
$$
since each allowed fraction is at least $1/(R+1)$. This is at most $a$, even when no occurrence of the evaluation fits the piece. Our original progression has length at most $L/d+1\le L/d'+1\le Da$. This length bound is important when the two masks almost cancel.

## 3. Two descriptions of a set

Call nonzero steps $u,v$ separated if $iu=jv\bmod q$ has no solution with $1\le |i|,|j|\le T$, where $T=D^{24}$. Suppose a set of size $0<a\le q/2$ has two signed progression descriptions whose steps are separated across the descriptions, whose total coefficient magnitudes have product $P_0\le D^4$, and whose individual lengths are at most $Da$. We claim
$$
                             a\le3P_0 .                      \tag{2}
$$

First, two such progressions have intersection density differing from the product of their densities by at most $2/\sqrt T$. Use the additive Fourier transform normalized by $1/q$. The coefficient of a step-$u$ progression at frequency $t\ne0$ has magnitude at most $1/(2|tu|_q)$, by geometric summation, with $|\cdot|_q$ least absolute residue. The sum of squares where $|tu|_q>T$ is at most $1/T$. At each nonzero frequency either this tail condition holds or its step-$v$ counterpart holds, by separation. Parseval and Cauchy–Schwarz give the stated estimate. Applying it to the two descriptions of the same indicator gives
$$
                a/q\le 2(a/q)(1-a/q)\le 4P_0/\sqrt T\le 4D^{-8}.
$$

Next, two such progressions meet in at most
$$
                        2+Da/T+2(Da)^2/q
$$
points. The index pairs of intersections lie in a rectangle of side lengths at most $Da$. If collinear, successive points differ in some coordinate by more than $T$, and along the line one may always use the coordinate with larger absolute slope component. Otherwise triangulate their convex hull using all the points, subdividing edges when necessary. With $l$ points this gives at least $l-2$ triangles, by Euler's formula. Each has area at least $q/2$ since the two difference vectors satisfy the same nonzero linear relation modulo $q$ and their nonzero integer determinant is divisible by $q$. This proves the bound. Summing over progression pairs gives
$$
              a\le 2P_0+a(P_0D/T+2P_0D^2a/q).
$$
The parenthesis is below $1/3$ by the density estimate. This proves (2).

## 4. Using the estimate twice

Choose $w\in G$ such that every step $d\mid M$ is separated from every $w d'$ with $d'\mid M$, and from every $2wd'$ with $d'\mid M$. There are at most $8\cdot4^k T^2<D^{52}$ exclusions by solving the short relations for $w$. All coefficients used are nonzero modulo $q$ since $q>|G|>T$.

For the smaller color of $B$, §§1–2 supply descriptions with steps $d$ and $wd'$ and product bound $D^2$. By (2) this color has size at most $3D^2$, also true if empty. Thus $\Delta_{2h} A(x)=B(x)+B(x+h)$ has at most $6D^2$ ones. The nonzero step $2h$ traverses a single cycle, so either $A$ is constant or its smaller color consists of at most $3D^2$ runs in this order. These are progressions of step $2wM$ of length at most the color size. Pair this description with §2 for $A$ itself. The coefficient product is at most $3D^3\le D^4$, giving a color of size at most $9D^3$ by (2).

Finally $A$ is the additive convolution of $F$ with $S=\delta_0+\delta_{-M}$. Apply the [sparse array argument](sparse-steps.md#1-a-sparse-array-lemma) to the small color $C=A$ or $1+A$. The proof applies to either since adding one does not affect convolution with a translate or dilation of the two-point set $S$. Explicitly $C*(wS)=S*(wC)$ for every $w\in G$ by symmetry of $F$, where $wS(x)=S(x/w)$. If $C(x)S(y)+S(x)C(y)$ were nonzero somewhere, each line of the form $x+wy=\text{constant}$ through that point would need another nonzero point by the convolution identity. These other points are distinct, exceeding the support bound $4|C|<|G|$. Thus $C=0$ or $S$. Since $A$ has even weight, $1+A$ has odd weight and cannot be either. We obtain $A=0$ or $S$, proving that $F$ or $F+\delta_0$ is constant.

## 5. Removing a large factor of the window length

Here let $M=pB$ as in the extra option and use $D_*$ throughout instead of $D$. Write $F$ as the sum of the two projected lists with positions
$$
  j,\quad |j|\le K,\quad (j,B)=1,
  \qquad\text{and}\qquad
  pj,\quad |j|\le K/p,\quad (j,B)=1.
$$
This is inclusion-exclusion at $p$. Put $A=\Delta_B\Delta_M F$. On the first list take $\Delta_B$ first, on the second $\Delta_M$. Each leaves two windows of length $B$ in $j$, and the other difference doubles their number. Thus $A$ is a sum of at most eight projected intervals, of steps $1,p$ and with the unit filter modulo $B$. Here a list of length $B<q$ in $j$ is injective at either step. After up to two more differences we therefore allow $R=32$.

Here is the precise modification of §2. For a translated step-$p$ list split the integer positions $pj+c$ into intervals at multiples of $q$, at most $p+1$ pieces. Each becomes a residue class modulo $p$ inside an ordinary interval. After cutting at all ends and fixing $x\bmod p$ there are at most $R$ active masks, since each original list contributes at most one lift at a given position. More explicitly the successive pieces before fixing $x\bmod p$ have distinct classes if at most $p$ are present. If there are $p+1$ pieces, the first and last have disjoint ordinary intervals by the bound $B<q$. On each piece the tests modulo primes of $B$ are again exclusions of single residues since $p$ is invertible there. The two extra factors in the count of terms are at most $p+1$ for the cuts and $p$ for fixing the residue. The length proof includes this residue in $d_0$. The slack in the bound $D_*$ covers the factor $(p+1)p$ since the actual term count is bounded by $(4R+1)(p+1)p R^k\cdot2\cdot3^R(R+1)^k$. Thus the steps remain divisors of $M$.

Choose $w$ as in §4. The two descriptions of $\Delta_{wB}\Delta_{wM}A$ come from commutation as before, replacing $w$ by $1/w$ on the other side. They give a color of size at most $3D_*^2$. Descend first to $\Delta_{wM}A$ by the runs of step $2wB$, giving a color of size at most $9D_*^3$. Descend next to $A$ by the runs of step $2wM$, giving a color of size at most $27D_*^4$. For this last pass the coefficient product may reach $9D_*^4$. The proof of (2) is unchanged: the density bound becomes $36D_*^{-8}$, and the absorbed coefficient is at most $9D_*^5/T+648D_*^{-2}<1/3$. The sparse array proof now takes $S=(\delta_0+\delta_{-B})*(\delta_0+\delta_{-M})$. The kernel of this product still consists of constants since either difference has kernel the constants and its image has even weight. Hence the same constancy conclusion follows.

## 6. Back to Lucas sequences

Use [the projected prefix comparison](rotating-mask.md#4-lucas-application) in the remaining cases after the preliminary real, squarefree and stride-two arguments. Failure gives the word $F$ up to rescaling and a possible constant, invariant under the signature period subgroup of size $(q-1)/t_q$. This input uses the largest prime but no dominance, as in [the growing-support proof](growing-overlap.md#1-one-denominator). The preceding claim therefore gives exactly the constancy obtained from its first test.

For $q>M$ use [separated endpoints](sign-fibers.md#separated-endpoints) after identifying the constant with the possible old valuation bit and excluding bit one by [the return comparison](full-quarter.md#1-what-is-visible-at-conductor-four). The endpoint and inverse-slope conclusions there finish for all odd exponents and powers of two. In case 2 use the rest of [the growing-support proof](growing-overlap.md) with $\epsilon=1/3$ by the stated size hypothesis. Both uses depend on those arithmetic drafts. The second case retains the extra residue and prime-count restrictions.

The [check](audit_two_differences.py) compares the two-step window formula and the commutation identity on 500 samples with $M>q$, and verifies 200 signed expansions against direct evaluation. These are checks of ingredients. They do not reach the large symmetry threshold, test Lucas sequences, or establish the theorem by computation. Run with Python 3.10 or later, assertions enabled.

~~~sh
python3 -B audit_two_differences.py
~~~

No end-to-end Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively.
