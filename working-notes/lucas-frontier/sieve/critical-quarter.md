# The first odd dyadic coefficient recovers the quarter interval

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively. The local argument below is new work in this project and has not been verified in Lean. The application uses [the return theorem](return-rank.md) and the odd quarter obstruction in [Common quarter, §5](common-quarter.md#5-removing-the-test-on-multiples-of-d). We make no priority claim.

Take coprime nonzero integers $P,Q$ with
$$
 P\equiv2\pmod4,\qquad Q>0,\quad Q\equiv3\pmod4,\qquad P^2>4Q .
$$
In $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$ a witness means a prime outside $\Delta=P^2-4Q$ first dividing at the indicated index with odd valuation. Put $D$ equal to the squarefree part of $Q$.

**Claim.** For $n=2^a m\ge13$, $m>3$ odd, a witness exists whenever $D\mid m$. More generally the same [odd-level test (1)](common-quarter.md#a-stronger-assertion-when-d-does-not-divide-the-index) suffices for every $a\ge0$. Put $s=\prod_{\ell\mid D,\ \ell\nmid m}\ell$ over primes. With
$$
 T_m(x,u)=\sum_{m/4<j<m/2,\ (j,m)=1}
 (\lfloor jxu/m\rfloor-\lfloor jx/m\rfloor),\qquad
 \delta_t f(x)=f(tx)+f(x)
$$
computed modulo two, the sufficient test is
$$
 \delta_2\prod_{\ell\mid s}\delta_\ell\,T_m(x,u)=1
$$
for some nonzero residue $x$ and positive odd $u$ coprime to $m$. For example $(P,Q)=(6,7)$ gives $D=7$ and the progression includes $14,21,28,35,42,\ldots$. If $D=3$ the fully covered progression includes every multiple of 9 above the threshold. This does not settle all indices, the odd part three, or $Q\equiv1\bmod4$.

The usual comparison of conjugate blocks loses its signal at two. We split the block first. A comparison with the endpoint $2$ leaves the real signs constant up to a character. At two the comparison has a nonzero digit. A product of units indexed by consecutive odd powers exposes exactly the complementary digit. Reciprocity then transports the result to a calculation of real signs at the odd level.

## 1. The split and the finite places

Set $t=ms$, $C=|P|/\sqrt Q=2c$, $c^2\equiv3\bmod4$, $e=2^{\max(1,a)}$ and $K=\mathbb Q(\zeta_{2et})^+$. Write $K_t=\mathbb Q(\zeta_t)^+$. Use $z=\zeta_t$, $\theta=\zeta_{2e}$, $w=z^s$. Let
$$
 \xi=X+X^{-1},\qquad X=w\text{ if }a=0,\quad X=\theta w\text{ otherwise},
 \qquad W=\frac{\xi+C}{\xi+2}.
$$
The quadratic conductor $4D$ divides $2et$. For any embedding the sign of $W$ is the sign of $C$ since $|C|>2$ and $|\xi|<2$. It gives the quadratic character $\chi$ of conductor $4D$. For any automorphism $h$, $hW/W$ has a constant sign, positive if $\chi(h)=1$. The odd component of $h$ modulo $t$ can be prescribed arbitrarily while ensuring this equality, by adjusting $h\bmod4$ since $D\equiv3\bmod4$.

The denominator $\xi+2=(1+X)(1+X^{-1})$ is a unit, since $-X$ has order divisible by at least two distinct primes. The order of $X^2$ is $n$, so the norm of $Q(C^2-\xi^2)$ from the real field of level $n$ is the homogeneous cyclotomic factor. Under failure the [order and unique-place argument](common-quarter.md#1-a-real-factor-with-a-changing-sign) makes its odd valuations even except possibly above $p$ when $m=p^j$, $a=0,1$. At any odd place away from $Q$ the factors $C+\xi$ and $C-\xi$ cannot vanish together unless $\xi$ vanishes. This last possibility requires $a=1, m=p^j$, at $p$, since $-X^2$ then has prime-power order. There $\xi$ has valuation one in the full cyclotomic field, and an integral $C$ of positive valuation has valuation at least $\varphi(m)/2>1$. Thus all valuations of $W$ above $p$ are uniform for $a=1$. At a prime of $Q$, $C$ has negative valuation and the valuations of $W$ are uniform.

Consequently $hW/W$ has even valuations at odd places with the sole possible exception $a=0,m=p^j$ at $p$. There a zero requires $p\nmid Q$ because $\xi$ is a unit. Hence $p\nmid D$, $s=D>1$. The test unit in §4 below will reduce to one there. When $a=2$ we will instead use $W$ itself, accounting for its uniform poles explicitly.

## 2. The dyadic rule and the odd level

The dyadic completions of $K/K_t$ are totally ramified of degree $e$ by cyclotomic inertia. The full cyclotomic field above $K$ adds only an unramified extension or splits there, since $t>1$ is odd. Thus calculations may be made using $\pi=\theta-1$, of integral valuation one when $v(2)=e$. For a real uniformizer use
$$
 \lambda=\frac{\theta w+\theta^{-1}w^{-1}}{w+w^{-1}}-1,
 \qquad \lambda/\pi\equiv1\bmod\pi .
$$
This follows from $w+w^{-1}$ being a dyadic unit and $w-w^{-1}\equiv w+w^{-1}\bmod 2$. Write $\operatorname{Tr}$ for the sum of the absolute binary traces of the residue fields of $K_t$ over two. In the residue algebra put $\eta_j=z^j+z^{-j}$ and $b_j=1/\eta_j$ for $t\nmid j$.

Here is the local fact used below. At a dyadic place let $r$ be odd with $0<r<2e$. If $v(A)\ge r$, $v(B)\ge2e-r$, the Hilbert symbol of $1+A,1+B$ has bit
$$
 \operatorname{Tr}_{\rm res}\big(\overline{AB/4}\big).
$$
When the sum of valuations exceeds $2e$, solve $u-ABu^2/4=1$ by Hensel and norm $1+(Bu/2)(1+\sqrt{1+A})$. For equality a zero trace suffices by the same equation and the Artin-Schreier criterion. Conversely let $k=(r-1)/2$ and $\rho=(\sqrt{1+A}-1)/\lambda^k$. Its polynomial is Eisenstein with linear coefficient $L=2/\lambda^k$ of valuation $l=e-k$ and constant term $-J=-A/\lambda^{2k}$ of valuation one. A unit norm has form $u^2-Luy-Jy^2$ with $u$ a unit and $y$ integral. Since $v(B)=2l-1$, reduction modulo $\lambda^{2l-1}$ forces $v(u-1)\ge l$ and $v(y)\ge l-1$. Indeed below $2l-1$ the leading orders of $u^2-1$ and $Jy^2$ are even and odd respectively, and $Luy$ is higher than $Jy^2$ if $v(y)<l-1$. Thus modulo $\lambda^{2l}$ one has $B\equiv-Ly-Jy^2$. Multiplying by $J/L^2$ gives trace zero since $J/L^2=A/4$.

For a dyadic unit $u$ at the unramified odd level define its digit $L(u)$ by $(u/v^2-1)/2$ reduced modulo two, where $v^2\equiv u\bmod2$. It is additive on products. The local rule at $e=1$ gives the binary trace of the product of digits. In particular
$$
 L(\eta_j)=b_j,\qquad
 L(E_t(2x,u))=\frac1{1+z^x}+\frac1{1+z^{xu}},
$$
using the same trace symbols for their characteristic-zero lifts. Indeed $L(y)^2=(\sigma_2 y-y^2)/(2y^2)\bmod2$ with $\sigma_2$ doubling exponents. Apply this to $\eta_j$ and to $1-z^j$, noting that odd roots of unity are squares. Here $E_t(x,u)$ is the real sine unit of [Common quarter §2](common-quarter.md#2-pairing-with-units).

At this odd level, global reciprocity converts $\operatorname{Tr}(b_s L(E_t(x,u)))$ into the overlap of the negative signs of $\eta_s$ and $E_t(x,u)$, since both are global units. The first word is the quarter word at $m$. Taking the norm through $s$ as in Common quarter gives
$$
 \operatorname{Tr}(b_s L(E_t(x,u)))=\prod_{\ell\mid s}\delta_{\ell^{-1}} T_m(x,u)                 \tag{1}
$$
for $m\nmid x$, $x$ prime to $s$ and $u$ odd and prime to $t$. Replacing $b_s$ by $b_{hs}$ translates $x$ by $h^{-1}$. All needed $x\bmod m$ and unit multipliers lift by CRT. Inverting a difference multiplier simply translates the test.

## 3. The digits of the split factor

In $K$ one has $W=1+2(c-1)/(\xi+2)$. Write $i=\theta^{e/2}$. In the full field $c/i$ lies in the odd cyclotomic field by the quadratic conductor of $-D$. It equals one modulo two locally because $(c/i)^2\equiv1\bmod4$ and the odd field is unramified. Thus $c-1$ has leading term $\pi^{e/2}$. Also $2/\pi^e$ has residue one. It follows for $e=2$ that
$$
 W\equiv1+\lambda^3 b_s\pmod{\lambda^4}.
$$
Residue coefficients here and below may be lifted from the unramified field.

When $e\ge4$, the binomial expansions of $\theta^e=-1$ and $i=\theta^{e/2}$ show that $2/\pi^e$ and $(c-1)/\pi^{e/2}$ are one modulo $\pi^2$. The exponent $3e/2$ is even, so replacing $\pi^{3e/2}$ by $\lambda^{3e/2}$ changes nothing modulo $\pi^{3e/2+2}$. Since $\xi+2\equiv \eta_s(1+\lambda)\bmod\lambda^2$,
$$
 W\equiv 1+b_s(\lambda^{3e/2}+\lambda^{3e/2+1})\pmod{\lambda^{3e/2+2}} .
$$
The same formula with $b_{hs}$ holds for $hW$, since negating $c$ changes $2(c-1)$ by a multiple of four and an odd power of $\theta$ gives the same linear term relative to the corresponding trace. Divide by the square of $1+\lambda^{3e/4}\sqrt{b_s}$, lifting the square root from the residue field. This leaves a representative
$$
 1+\lambda^{3e/2+1}B_s\pmod{\lambda^{3e/2+2}},\qquad
 B_s=\begin{cases}b_s+b_{s/2},&e=4,\\b_s,&e\ge8.\end{cases}
$$
Indeed the cross term from squaring contributes only at $e=4$, and $\sqrt{b_s}=b_{s/2}$ with modular halving. This odd valuation is what permits the critical pairing. The uncorrected even valuation would not suffice.

## 4. The two smallest powers

For $e=2$ pair $hW/W$ against $E_{4t}(x,u)$ for arbitrary $h$ with $\chi(h)=1$. Take $x$ odd, prime to $s$ and nonzero modulo $m$, and $u$ odd prime to $t$. In the possible old-prime case of §1 take $u\equiv1\bmod8s$ so that the unit reduces to one above $p$. All finite odd and all real symbols are trivial.

For $e=4$ pair $W$ against $E_{8t}(x,u)$. Choose $u\equiv\pm1\bmod16$ so $\chi(u)=1$, which leaves its odd component free. We detail why the real and odd contributions are trivial.

* The poles above an odd rational prime are uniform. Outside the conductor the product of the residue symbols is trivial by the positive norm of the unit. At a prime dividing $t$, remove its entire power. Reduction gives a conjugate of the unit at the remaining conductor $8t'$ in the same residue fields, since the removed part is totally ramified. This reduced norm is positive for $t'>1$ by the dyadic fiber calculation of Common quarter §2, or by even degree from level 8 if $t'\mid x$. For $t'=1$ the unit at 8 is $\pm1$ by the choice of $u$ and still has positive norm.
* At infinity the sign of $W$ is $\chi$. For unit $x$ the sign product over the negative character set is the sign of a permutation by $u$ on one character coset in $(\mathbb Z/16t)^\times/\langle8t-1\rangle$. This is the opposite-lifts argument of [Common quarter §4](common-quarter.md#4-when-b0). Each coset has size $2\varphi(t)$ and the order of $u$ divides $\varphi(t)$ by the choice modulo 16, so the permutation sign is positive. For nonunit $x$ reduce to $t'=t/(t,x)>1$. If the character descends the same proof works there, accounting for repeated fibers. Otherwise half of each fiber is selected and the full unit norm at the smaller level is positive.

For either $e=2$ or $4$ the test unit, up to a local square, has coefficient at $\lambda$ equal to
$$
                 (1-u)/2+ L(E_t(2y,u)),
          \qquad y=x/(2e)\pmod t.
$$
Indeed write $\zeta_{2et}^x=\theta^j z^y$ with $j$ odd and differentiate the sine quotient to first order in $\pi$ modulo two. Its constant residue can be removed by a square from the unramified field. The constant bit $(1-u)/2$ pairs to zero since $b_s+b_{hs}$ and $b_s+b_{s/2}$ both have zero total trace by permutation.

At $e=2$ use $h=2\bmod m$ with $\chi(h)=1$. At $e=4$ use $B_s$ directly. The critical rule of §2 and (1) give the vanishing of the proposed test under failure in both cases.

## 5. All larger powers by a single product

Take $e\ge8$ and put $d=e/2$. For any $x$ prime to $s$ and nonzero modulo $m$, set
$$
 Y_x=\theta^{-(d/2)^2/2}z^{-xd/4}
 \prod_{j=1,3,\dots,d-1}(1-z^x\theta^j) .
$$
This is real by inversion since there are evenly many factors and the monomial removes half of each total exponent. Every factor is a unit since its root has even order and a nontrivial odd part. Pair $Y_x$ with $hW/W$ where $h$ is any odd-level automorphism lifted with $\chi(h)=1$. All real and odd-place symbols vanish.

**The key calculation.** Up to a local square, $Y_x$ is
$$
                   1+b_x\lambda^{d-1}\pmod{\lambda^d}.
$$
To see this, work modulo $\pi^d$ in the full field, a truncated power series ring in $\pi$ over its residue field. Differentiation with respect to $\pi$ is legitimate since $d$ is even in characteristic two. Put $Z=z^x$. The monomial has zero logarithmic derivative since its exponent of $\theta$ is even. Hence the logarithmic derivative is
$$
 \frac1\theta\sum_{j=1,3,\dots,d-1}\frac{Z\theta^j}{1+Z\theta^j}
 =\frac1{\theta(1+Z^d)}
     \sum_{k=1}^d Z^k\sum_{j=1,3,\dots,d-1}\theta^{jk}.
$$
The inner sum is $\theta^k(1+\theta^{2k})^{d/2-1}$. For even $k$ it vanishes modulo $\pi^{d-1}$. For odd $k$ it equals $\pi^{d-2}$ modulo $\pi^{d-1}$. Thus the coefficient at $\pi^{d-2}$ of the logarithmic derivative is
$$
         \frac{Z+Z^3+\cdots+Z^{d-1}}{1+Z^d}=\frac1{Z+Z^{-1}}=b_x,
$$
with every lower coefficient zero. The same leading term holds in $\lambda$ since $\lambda=\pi+O(\pi^2)$. As $Y_x$ is real, its expansion in $\lambda$ has coefficients in the real field's residue field. The derivative shows all lower odd powers vanish. The even terms, including the nonzero constant, form a square modulo $\lambda^d$ by perfection of the residue field. Dividing by it proves the calculation.

The odd depths $3e/2+1$ and $d-1$ sum to $2e$, so reciprocity gives
$$
             \operatorname{Tr}((b_s+b_{hs})b_x)=0 .
$$
Finally $b_x=L(\eta_x)$ and $\eta_x=E_t(2x,t+2)$. By (1), writing $A(x)=\prod_{\ell\mid s}\delta_{\ell^{-1}} T_m(x,m+2)$, this makes $A$ invariant under every unit multiplier. The harmless factor two in the argument ranges through all residues. For any odd unit $u$ the floor cocycle gives
$$
 \delta_u T_m(x,m+2)=\delta_2 T_m(x,u)
$$
by telescoping the two orders of multiplication. Thus the claimed test must vanish.

For $s=1$ the impossibility of a doubling period for $m>3$ is exactly [Common quarter §5](common-quarter.md#5-removing-the-test-on-multiples-of-d), including radical descent and retaining 9 for powers of three. This finishes the claim subject to the earlier written inputs.

## Limit of the comparison

If instead $Q>0$ is one modulo four with $2\parallel P$, then $c^2\equiv1\bmod4$. The same obstruction appears for $4\mid P$, $Q<0$ in the other normalization $c^2=\Delta/(-4Q)$. In both cases $v_2(c-1)\ge1$ since $(c-1)(c+1)$ has valuation at least two. Thus $W$ is one modulo four at dyadic places and has trivial quadratic pairing there with every unit. The proof above relies on the first odd digit of a genuinely ramified square class.

## Checks

Run [audit_critical_quarter.py](audit_critical_quarter.py) with Python 3.10 or later. It multiplies the higher-level products in truncated power series over the field of 256 elements in 1,524 cases, checks 141,524 real character products at level $8m$, and directly checks 88,270 recurrence terms satisfying the progression or a positive finite sign test. These are finite checks, not a proof of the unbounded statements.
