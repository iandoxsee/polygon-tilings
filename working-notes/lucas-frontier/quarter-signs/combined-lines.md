# Prime powers and nearby rational slopes at once

[Local checks](check_combined_lines.py) · [Single-prime input](../sieve/few-supports.md) · [Earlier midpoint reflection](../../../dominoes/lucas-gaps.md)

**Proof draft for review.** Fix any coprime nonzero Lucas parameters $P,Q$ whose root ratio is nontorsion. A witness at $n$ first divides $U_n$ at that index, avoids $P^2-4Q$ and occurs with odd valuation. Either sign of the discriminant is allowed.

For all but $O_{P,Q}(X^{0.972})$ primes $p\le X$, the following hold simultaneously.

* Every $p^i$ with $i\ge1$ has a witness.
* For **every** other prime $q\le X$ satisfying the following proximity test, $pq$ and every $q^j$ with $j\ge1$ have witnesses. Thus in particular $p^2,pq,q^2$ all work.

The test asks for coprime integers $A,B$ with
$$
  1\le |A|,B\le X^{0.065},\qquad 0<|Bq-Ap|\le X^{0.22},
$$
where either $|A|\ne B$ or $4\mid Bq-Ap$. For example, this allows all prime $q$ of the form $2p+h$ in range, **including $2p\pm1$**. It also allows all $q=p+4j$ in the indicated window. No assumption on the abundance of prime values of these forms is needed.

The result is a bound for exceptional **centers** after allowing all those partners. The [earlier estimate for two-prime supports](../sieve/few-supports.md) does not directly control such thin sets. We use its one-prime estimate and frequency method. The two new ingredients here are reflection with unequal slopes and a separate sieve for an old prime that itself varies on the line. The statement does not assert all $p^i q^j$ or an eventual threshold.

## 1. Reducing to a square with a possible twist

Fix one line $Bq-Ap=h$ from the test and write $p=p_0+Bt$, $q=q_0+At$ for integral $t$. We may use an interval of length $O(X)$ containing all relevant $t$. Put
$$
 Y=X^{100/161}.
$$
Remove $p\le Y$ or $q\le Y$, losing $O(Y)$ points per line by injectivity. The roots of $Z^2-PZ+Q$ are $\alpha,\beta$ and $g=\alpha/\beta$. Failure at $pq$ forces
$$
 C_{pq}=\Phi_{pq}(\alpha,\beta)=\pm W y^2,\qquad W\in\{1,p,q\}.
$$
Indeed by [the order calculation](local-words.md) off-index primes in this factor would otherwise supply a witness. Only the larger index prime can divide it. For $q\mid C_{pq}$ the order modulo $q$ is $p$, so $q\equiv\pm1\pmod p$ and $p\mid h\pm B$ for one sign. Thus $h=\pm B$ since $p>Y$. Likewise $p\mid C_{pq}$ requires $h=\pm A$. Consequently a twist needs one of at most **four offsets for each slope**. We keep either sign throughout.

At a split prime $\ell\equiv1\bmod4$ avoiding $2PQ(P^2-4Q)$, use a reduction of $g$ and the Legendre character $\chi$ at $\ell$. Define
$$
 T_\ell(t)=\chi\big((g^{pq}-1)(g^p-1)(g^q-1)(g-1)\big),
$$
using exponents modulo $\ell-1$ even for formal values of $t$. Whenever all factors are nonzero this equals $\chi(C_{pq})$ at the prime pairs in question by Möbius inversion, since $\varphi(pq)$ is even and inversion preserves the quadratic character.

## 2. Reflecting unequal slopes

For untwisted squares use auxiliary primes
$$
 Y/2<\ell\le Y,\qquad \ell-1=sR,\qquad
 R>Y^{0.61}\text{ prime},\qquad g^s\ne1.
$$
Write $g=\gamma\zeta$ with $\gamma^s=1$, $\zeta$ of order $R$. We can require $4\mid\operatorname{ord}(\gamma)$. There are $\gg_{P,Q}Y/\log Y$ choices. Here and below the implied statements concern sufficiently large $X$.

For clarity this uses the [large-factor supply in Few supports §1](../sieve/few-supports.md) in the fixed progression $1\bmod C2^{j+1}$, where $C=16|P^2(P^2-4Q)|$. Before the order condition the positive fraction in this progression has a lower bound independent of the fixed $j$ by $0.4999+2\log(0.5001/0.39)<1$. As in [Power box §2](../sieve/power-box.md), choose $j$ large and fixed so the fraction splitting completely in $K(g^{1/2^j})$ within that progression is smaller than half this bound, $K=\mathbb Q(\zeta_{C2^{j+1}})$. The relative degrees grow without bound by the abelian tower argument there. Removing these primes makes $g$ a non-$2^j$-power and its order divisible by four. Removing $g^s=1$ costs at most $O_{P,Q}(Y^{0.78})$ primes by the product of the nonzero Lucas terms through $Y^{0.39}$. By dyadic pigeonholing and averaging over the candidate $s$ in one dyadic interval there is a **single** $s<Y^{0.39}$ with
$$
 J\gg_{P,Q}Y/(s\log^2 Y)
$$
such primes. Their $R$ are distinct.

Fix $t\bmod s$ giving both $p,q$ odd. Put $U=\gamma^p$, $V=\gamma^q$. In $\mathbb F_R$ set
$$
 u=-p_0/B,\qquad v=-q_0/A.
$$
These are distinct since $0<|h|<R$. When $x=t\bmod R$, reflect $x\mapsto u+v-x$ while **keeping $t\bmod s$ fixed**. The exponent $pq$ modulo $R$ is $AB(x-u)(x-v)$, invariant under reflection. Avoid $x=u,v$, the only possible zeros from the varying terms. The product of the two scores is
$$
 \chi\big(
 (U z^B-1)(V z^A\zeta^{A(u-v)}-1)
 (U z^{-B}\zeta^{B(v-u)}-1)(V z^{-A}-1)
 \big),\qquad z=\zeta^{x-u}.
$$

Here is why this has small mean. Substitute $z=y^s$ for uniform $y\in\mathbb F_\ell^\times$. The first and fourth Laurent factors have zeros with trivial $R$-component, since all of $s,A,B$ are prime to $R$. The second and third have zeros with nontrivial $R$-component, as $u\ne v$. This statement uses the prime-power decomposition of the finite order of a nonzero element over the algebraic closure. In detail, in the second group the $R$-component of $y^s$ must equal $\zeta^{v-u}$. Each factor is separable away from zero. If $|A|\ne B$, the first and fourth have different numbers of roots, $sB$ and $s|A|$. Thus some nonzero root occurs just once. If $|A|=B$, then $B=1$. At $A=1$ the first and fourth would share a root only if $\gamma^{p+q}=1$, impossible since $4\mid h=q-p$ and $p+q\equiv2\bmod4$. At $A=-1$ a shared root requires $\gamma^{p-q}=1$, impossible since $4\mid h=q+p$. These statements hold on the whole fixed residue class.

Clearing negative exponents by an even power of $y$ gives a polynomial of degree $O(s(|A|+B))$. The multiplicative character bound of Weil (Lidl and Niederreiter, *Finite Fields*, 2nd ed., Theorem 5.41) gives absolute mean
$$
 \ll s(|A|+B)/\sqrt\ell+1/R=o(1),
$$
since $0.065<0.11\cdot100/161$. The two omitted residues cost $O(1/R)$. Thus at least $1/4$ of all $x$ give a negative product for large $X$. Reflection permutes the domain, so at least $1/8$ give $T_\ell=-1$. On an actual pair $p,q>Y$ none of the factors vanish, since neither prime is $R$. An untwisted failure therefore gives $T_\ell=1$.

## 3. The count on a line

Use the indicator of $T_\ell=-1$ minus its mean in $x$, separately on each residue class modulo $s$ as above. Write $t=b+sk$. The score has mean zero in $k\bmod R$ and absolute value at most one, and is $\le-1/8$ on the relevant failures. Fourier expansion uses frequencies $j/R$, $0<j<R$, with sum of squared coefficients at most one per test by Parseval. Across tests the frequencies are distinct and spaced by at least $(s/Y)^2$ modulo one. By the dual large sieve as in [Few supports §2](../sieve/few-supports.md), the sum over $k$ of the squared aggregate score is
$$
 \ll \big(X/s+(Y/s)^2\big)J.
$$
Sum over at most $s$ residue classes, then divide by $(J/8)^2$. The untwisted count on this line is
$$
 \ll (Xs/Y+Y)\log^2 Y\ll X^{100/161}\log^2 X.
$$

## 4. A moving old prime

For $W=p$ or $q$ we can avoid reflection altogether. Take $Z=X^{1/4}$ and **all** $\ell\in(Z/2,Z]$ in the fixed progression $1\bmod C$ of §2, excluding the finite bad primes. There are $J'\gg Z/\log Z$ by the prime number theorem for fixed progressions. The order of $g$ exceeds one and is smaller than both primes of the pair, so all factors in $T_\ell$ are nonzero there.

Use the score
$$
 S_\ell(t)=T_\ell(t)\,\chi(W(t)).
$$
Every twisted failure gives $S_\ell=1$. The first factor is periodic modulo $\ell-1$. The second has mean zero modulo $\ell$ because $W$ is affine with nonzero slope of magnitude below $\ell$. By CRT every nonzero Fourier coefficient of the score on the period $\ell(\ell-1)$ has reduced frequency denominator divisible by $\ell$. These frequencies cannot coincide across distinct tests, since no $\ell$ divides another $\ell'-1$ in this interval. They have spacing at least $Z^{-4}$. By Parseval and the same large sieve, the count is
$$
 \ll (X+Z^4)/J'\ll X^{3/4}\log X.
$$
This bound does not need a rank or valuation theorem about returning primes. It applies to each possible twist separately. The extra cost occurs only on the exceptional offsets identified in §1.

## 5. Combining all tests

There are $O(X^{0.35})$ choices of slope and offset, with $O(X^{0.13})$ requiring the extra twisted count. The discarded small inputs, untwisted failures and twisted failures cost in total
$$
 \ll X^{0.35+100/161}\log^2X+X^{0.13+3/4}\log X.
$$
By [Few supports, one prime](../sieve/few-supports.md), $O_\epsilon(X^{100/161+\epsilon})$ primes up to $X$ fail at some positive power. Count these once as centers and at most once per line as partners, since each line determines the center from the partner. Taking $\epsilon=0.0003$ proves the stated bound. If $p^2,q^2$ alone are wanted the same direct reflection as in §2 works, since at $p^2$ the reflected $x\mapsto-x$ fixes $x^2$ and the only denominator pair has distinct roots by $4\mid\operatorname{ord}(\gamma)$. The result allowing all powers uses the cited estimate.

One may replace $0.065,0.22$ by fixed positive $a,b$ satisfying $a<11/161$, $2a+b<61/161$, for a power saving. In particular for a fixed unequal rational slope one may take offsets through $X^{61/161-\epsilon}$. The power saving permits infinitely many exceptions. None of the exponents are claimed optimal.

## 6. A single progression left over for the unit slope

One can keep the same exceptional-center bound and include all $0<|q-p|\le X^{0.22}$ with just one progression left over per center. More precisely there is an odd squarefree $D=D(X)$ with
$$
 \log D\asymp_{P,Q}\log X/\log\log X
$$
such that, outside the same enlarged exceptional set of $O_{P,Q}(X^{0.972})$ centers, every such partner has all its prime powers covered. A failure at $pq$ in this window would force both
$$
 q-p\equiv2\pmod4,\qquad q\equiv-p\pmod D.
$$
In particular, on further excluding $O_{P,Q}(X/\sqrt D)$ centers **all** offsets through $\sqrt D$ work, including both twin offsets. Indeed for a fixed nonzero offset $h$ the remaining centers satisfy the single class $2p\equiv-h\pmod D$. Sum the bound $X/D+1$ over these offsets. This inclusion of twin offsets uses the extra loss.

Here are the uniformity details. In the unit-slope case with $h=q-p$ we may remove the small inputs as before. Nonzero $h$ is even, so there is no twist. Use the [weighted splitting estimate in Midpoint reflection §2](../../../dominoes/lucas-gaps.md) at each prime
$$
 d\in[L,2L],\qquad L=c\log Y/\log\log Y
$$
for sufficiently small fixed $c>0$. Let $D$ be their product. The logarithmic size follows from the prime number theorem. Use $Y^{0.9}\le Z\le Y$ for the dyadic upper endpoint, $\ell\equiv1\pmod{Cd}$, $\ell-1=sR$ with prime $R>Z^{0.61}$ and $g^s\ne1$. The same large-factor supply with logarithmic modulus as in Few supports §1 applies on each such dyadic interval. Before removing $d$th powers of $g$, the combined weight $\sum (\log\ell)/\ell$ is $\gg(\log Y)/d$. The loss is $O((\log Y)/d^2+\log d)$ as in the cited splitting argument, smaller than half for this choice of $c$. Thus some interval supplies $\gg Z/(d\log Z)$ primes with $d\mid\operatorname{ord}(\gamma)$. Choose a common $s$ as before, retaining $\gg Z/(sd\log^2 Z)$ primes.

On the classes $d\nmid p+q$ the reflection in §2 now works for this $d$ because $\gamma^{p+q}\ne1$. Ignore other classes, since $d\mid s$. Also $R>|h|$ for large $X$. The bound in §3 becomes
$$
 \ll d\log^2 Z\,(X Z^{-0.61}+Z).
$$
Even after summing over all $d$ and all offsets this is $O(X^{0.89})$, since $1-0.9\cdot61/161+0.22<0.88$. Count small inputs and prime-power exceptions over these lines as in §5. Outside the resulting exceptional set every missed pair has $d\mid p+q$ for every $d$ simultaneously. This proves the claimed restriction in the entire window.

## Checks

Run `python3 -B check_combined_lines.py` with assertions enabled. The integer audit compares 2,574 recurrence and character calculations, finds 13 instances of a returning prime, checks 54,659 reflected products on 769 formal residue classes, and checks centering and separation for 1,040 possible twist frequencies. It does not verify any asymptotic estimates or the imported results.

## 7. Conditional variant for the remaining offsets

If one assumes GRH for the Dedekind zeta functions of
$$
 E_d=\mathbb Q(\sqrt{P^2-4Q},\zeta_d,g^{1/d})
$$
at odd primes $d$, the original power-saving exceptional bound $O_{P,Q}(X^{0.972})$ includes **all** offsets $0<|q-p|\le X^{0.22}$ without the additional loss in §6. Take $L=2\log X$ there. The prime number theorem now gives $D>2X$, so $D\mid p+q$ is impossible.

To check the larger $d$ range, keep $Z=Y$ in §6. The [same splitting field estimates](../../../dominoes/lucas-gaps.md) give $n_d=[E_d:\mathbb Q]\ge d(d-1)$ and $\log|\operatorname{disc}(E_d)|\ll n_d\log d$. A discarded prime splits completely in $E_d$. The weighted prime ideal theorem on GRH, in the form used in [Rough order §4](rough-order.md), bounds the number in $(Y/2,Y]$ by
$$
 O\left(\frac{Y}{d(d-1)\log Y}+\sqrt Y\log Y\right)
 =o\left(\frac Y{d\log Y}\right).
$$
Indeed each split prime contributes $n_d\log\ell$ to $\psi_{E_d}(Y)$. The initial supply is uniform at these logarithmic moduli. The rest of §6 is unchanged. This extra hypothesis is used only for this last variant.
