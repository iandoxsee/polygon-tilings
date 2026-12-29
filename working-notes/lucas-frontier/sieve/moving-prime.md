# One moving prime with all small supports at once

**Proof draft for independent review.** Can we choose a prime $p$ **before** deciding either its exponent or which smaller primes to use? Let $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$ with $P,Q$ coprime nonzero integers and nontorsion root ratio. A witness at $n$ is a prime outside $\Delta=P^2-4Q$ first dividing the sequence at positive index $n$ with odd valuation. Real and complex roots are allowed.

Write
$$
 n=p^a M,\qquad a\ge1,\qquad (p,M)=1,\qquad B=\operatorname{rad}(M).
$$
Only the primes in $M$ count against the budget on $B$. Their exponents can be arbitrarily large. For example $M=3^{100}5^{200}$ costs just $15$.

**All exponents.** For any $A,\epsilon>0$ there is a $c=c(A,\epsilon)>0$ such that, apart from $O_{A,\epsilon}(X^{100/161+\epsilon})$ primes $3\le p\le X$, a witness exists simultaneously for every admissible choice with
$$
 |P|,|Q|\le(\log p)^A,\qquad
 B\le\exp\left(c\,\frac{\log p}{\log\log p}\right).
$$
The bound on $B$ eventually exceeds $\exp((\log p)^{1-\eta})$ for each fixed $\eta>0$. It remains smaller than every fixed positive power of $p$.

**Power budgets.** Fix $0<\sigma<11/111$. For all but $O_{A,\sigma}(X^{1-\delta})$ primes $p\le X$, for some $\delta=\delta(\sigma)>0$, allow $B\le p^\sigma$ for all those coefficient pairs and every $a$ **other than two**. For each fixed $0<\eta<1$, §4 also includes $a=2$ when $2^{v_2(M)}\le(\log p)^{1-\eta}$, allowing constants to depend on $\eta$. Thus for a fixed sequence almost every prime $p$ works simultaneously for every exponent and every odd $M$ of this radical size.

![Radical budgets for the three ranges of the exponent of p.](moving-prime.svg)

The illustration uses $\sigma=0.09$ and $\eta=1/2$. We do not claim a power budget for every $M$ at $a=2$. The power results still allow infinitely many exceptional primes. This is a strengthening for typical prime bases of the [fixed-multiplier result](free-prime.md), which has no exceptional large primes in its own range.


## 1. Returns and exponent choices

Work on $X<p\le 2X$, writing $L=\log X$, $W=\log L$. Let $D$ be an upper bound for $B$ on this scale, so $D=X^{o(1)}$ or $D=(2X)^\sigma$. At a return, a prime $q$ dividing both $n$ and the homogeneous factor $C_n=\Phi_n(\alpha,\beta)$ has complementary order $H=n/q^{v_q(n)}$ dividing $q\pm1$. The [order argument](all-supports.md#1-remove-returns-then-bound-the-exponents) forces $q=p$ because $p$ exceeds all the other primes by more than one. Thus $H=M\le2X+1$ and $p\mid U_H$.

There are at most $D X^{o(1)}$ candidates $H$. Indeed for each fixed radical $B\le D$, the number of primes $k=\omega(B)$ is $O(L/W)$ by $k!\le B$. Exponent vectors of sum at most $C L$ number at most $\binom{\lfloor C L\rfloor+k}{k}=\exp(O_C(L\log W/W))$ by the binomial bound, uniformly for fixed $C$. For each $H$, the number of possible $p$ is
$$
 \ll_A\min(HW,1+X/H)\ll_A\sqrt X\,W,
$$
using the size of $U_H$ and the two progressions. Hence the cost, including all coefficient pairs, is $D X^{1/2+o(1)}$.

In the absence of a return, [the uniform height argument](all-supports.md#7-the-coefficients-may-vary-too) at a failure gives
$$
 C_n=y^2,\qquad p^aM\le L^{O_A(1)}(pB)^2 .
$$
This already excludes $a\ge3$ for large $X$, since $M\ge B$ and $B\le D$. Also $M\le X^4$ for large $X$, so the same binomial estimate gives at most $D X^{o(1)}$ choices of $M$ overall. This step permits unbounded exponents even when every prime of $B$ can be chosen separately.

## 2. The budget for all exponents

Apply [the one-variable box bound](few-supports.md#1-a-common-small-part-of-the-period) with $Y=X^{100/161}$, $U=X$ and $Y^{1-\xi}\le Z\le Y$. For fixed $M,a,P,Q$ the target count is
$$
 X^{1+o(1)}\left(Y^{-0.61(1-\xi)}+Y/X\right)
 \le X^{100/161+(61/161)\xi+o(1)}. \tag{1}
$$
Choose $0<\xi<0.01$ with $(61/161)\xi<\epsilon/2$. There is one change to the proof. The prime $d$ protecting the reflection must avoid $B$, which may have many more than $O(W)$ prime factors. Choose it in
$$
 [\lambda L/W,2\lambda L/W]
$$
for a small fixed $\lambda>0$. The weighted supply before the nonpower condition is $\gg_{A,\xi}\log Y/d$ and the discarded weight is $O_A((\log Y)/d^2+W)$, by [the split-prime argument](all-supports.md#7-the-coefficients-may-vary-too). These constants can be uniform for $\lambda\le1$ since all the moduli are bounded by the same fixed power of $\log Z$. First choose $\lambda$ small enough that the loss is less than half the supply for large $X$. Then take $0<c<\lambda/3$. The product of primes in that interval has log asymptotic to $\lambda L/W$ by the prime number theorem, while $\log |2PQ\Delta B|\le(c+o(1))L/W$. Some $d$ is therefore available. The degree condition $B\le Y^{0.11-2\xi}$ holds for large $X$. All other losses from the box argument are $X^{o(1)}$. Summing (1) over $D X^{o(1)}=X^{o(1)}$ choices and restoring returns gives the result by dyadic summation.


## 3. A power of the moving prime

Take $0<\sigma<11/111$ and choose
$$
 \sigma/0.11<\theta<1-\sigma,\qquad Y=X^\theta .
$$
This nonempty interval explains the constant. Choose $\xi>0$ sufficiently small that $\theta(0.11-2\xi)>\sigma$. Then $B\le Y^{0.11-2\xi}$ for large $X$. As in (1) we will use
$$
 X^{1+o(1)}\left(Y^{-0.61(1-\xi)}+Y/X\right).
$$
After multiplication by $X^{\sigma+o(1)}$ the result still saves a fixed power, since both $0.61(1-\xi)\theta$ and $1-\theta$ exceed $\sigma$. This covers the choices of parameters, $M$ and $a=1,2$. The return cost is also acceptable.

**When $a=1$.** The [local test](all-supports.md#4-reducing-the-degree-to-the-radical) has just two corners. The one at exponent zero is constant as the residue $x=p\bmod R_*$ varies. At fixed unit residue modulo $s$ the other has the form $\chi(\Phi_B(G\zeta^x))$ for a nonzero constant $G$. Here $\ell-1=sR_*$, $R_*>Z^{0.61}$ is prime and $\zeta$ has order $R_*$. We need only the split-prime supply before the nonpower restriction, using $\ell\equiv1\bmod4$ and $(\Delta/\ell)=1$. All prime factors of $M$ are below $R_*$, so raising the ratio to $M/B$ preserves this component. Replacing $\zeta^x$ by $y^s$ over $\mathbb F_\ell^\times$ costs $O(1/R_*)$ in the mean. The polynomial $\Phi_B(Gy^s)$ has degree at most $Bs<Z^{1/2-\xi}$ and simple nonzero roots since $\ell\nmid Bs$. The Weil bound therefore gives mean $o(1)$. At least a quarter of the residues fail. The common-$s$ argument of [the box proof](few-supports.md#2-a-one-dimensional-estimate-in-every-box) now gives the desired estimate.

**When $a=2$ and $M$ is odd.** Here we give the fixed-sequence proof. Choose a fixed $j$ so large that among primes $\ell\equiv1\bmod 16|P^2\Delta|2^{j+1}$ the fraction with $g=\beta/\alpha$ a $2^j$th power is smaller than the fraction retained by the large-prime-factor sieve. This is exactly the [cyclotomic tower argument](power-box.md#2-auxiliary-primes) with its bound on $v_2(M)$ set to zero. For clarity, the sieve with cutoffs $0.4999,0.61$ retains an asymptotic lower fraction at least $1-0.4999-2\log(0.5001/0.39)>0.002$. The relative density removed in the fixed progression is the reciprocal of the degree of the radical extension over that cyclotomic field. This degree grows without bound by the linked argument, so a fixed $j$ suffices. Use $Z=Y$.

In the cyclic residue group these nonpowers have order divisible by four. After raising to $M/B$ this is still true because $M$ is odd. The $R_*$ component has odd order. Thus in the [one-variable reflection](all-supports.md#4-reducing-the-degree-to-the-radical) the constant $G$ at the odd corner still has order divisible by four, since the variable prime is odd. Its square cannot be a $B$th root of unity. This is the only purpose of the nonpower condition. The same bias and common-period estimates finish the proof.

## 4. A growing power of two in the multiplier

Here is a stronger version of the last step. Fix $0<\eta<1$. In the power budget with $a=2$ we can allow
$$
 2^{v_2(M)}\le(\log p)^{1-\eta}
$$
and all the coefficient pairs simultaneously. The constants can depend on $\eta$. This includes odd $M$. We detail the extra field estimate because the fixed-field density argument alone gives no such uniformity.

Write $v=v_2(M)$, choose $d=2^j\asymp W^3$, and put
$$
 K=\mathbb Q(\sqrt\Delta,\zeta_{2^{v+1}d}),\qquad E=K(g^{1/d}).
$$
We claim
$$
 [E:\mathbb Q]\gg_A 2^v d^2/W,\qquad
 \frac{\log|\operatorname{disc}E|}{[E:\mathbb Q]}\ll_A W .
$$
First let $K'=\mathbb Q(\sqrt\Delta,\zeta_8)$ and $K_\infty=K'(\mu_{2^\infty})$. This is abelian over $K'$. Exponent nine on all the dyadic roots of unity gives an automorphism $\sigma$ fixing $K'$. Indeed any quadratic field in the dyadic cyclotomic tower is contained in $\mathbb Q(\zeta_8)$, since squaring the units modulo $2^m$ for $m\ge3$ gives precisely the classes $1\bmod8$. Thus the automorphism on the tower extends fixing $\sqrt\Delta$.

If $x^{2^h}=g$ in this tower, put $\xi_0=\sigma(x)/x$ and $\omega=\tau(x)/x$ for any $\tau$ fixing $K'$. Both ratios are $2^h$th roots of unity. Commutativity gives $\tau(\xi_0)/\xi_0=\omega^8$. Thus $x^8/\xi_0\in K'$ and its $2^h$th power is $g^8$. Its degree is at most eight and it is nontorsion. By Northcott its logarithmic height has an absolute positive lower bound. Since $h(g)=O_A(W)$ in height notation, $2^h\ll_A W$. The Galois group over $K$ embeds into $\mu_d$ by its action on the radical, so if its order is $e$, the $e$th power of the radical lies in $K$. This gives $d/e\ll_A W$. Also $[K:\mathbb Q]\ge2^v d$, proving the degree bound.

The base field lies in a cyclotomic field of conductor at most $4|\Delta|2^{v+1}d$, so its log root discriminant is $O_A(W)$. Adjoin successive square roots of $\alpha$ through the $d$th root and do the same for $\beta$. At a nontrivial quadratic step with integral radicand $z$, the relative discriminant divides $(4z)$. At step $i$ in either tower, each conjugate of $z$ has log modulus bounded above by $O_A(W/2^{i-1})$. Thus the log root discriminant increases by at most $\log2+O_A(W/2^i)$ there. The resulting field contains $E$, and the tower formula gives the stated bound.

Take split primes $\ell\equiv1\bmod 2^{v+1}d$ with the other large-factor conditions as in §2. This modulus times $4|\Delta|$ is polylogarithmic in $Z$, and imposing $(\Delta/\ell)=1$ costs at most half the unit classes in the progression. The available weight is $\gg_{\xi,A}(\log Y)/(2^v d)$. Where $g$ is a $d$th power, the primes split completely in $E$, since conjugates of $g$ are $g$ or $g^{-1}$ and all roots of unity are present modulo $\ell$. Ramified primes are excluded by the conductor and radical bounds above, since $\ell$ avoids $2Q\Delta$. The [weighted splitting estimate](../../../dominoes/lucas-gaps.md#2-a-useful-supply-of-primes) bounds the lost weight by
$$
 O_A\left(\frac{W\log Y}{2^v d^2}+W\right)
 =o\left(\frac{\log Y}{2^v d}\right).
$$
Indeed $W/d\to0$ and $W2^vd/\log Y\ll W^4/L^\eta$. The factor $2^vd$ costs only a power of $L$ in the box count.

At each surviving prime the 2-part of the order of $g$ is at least $2^{v+2}$ by cyclicity. Passing to $g^{M/B}$ removes $\max(0,v-1)$ powers of two from its order. The large component has odd order and the variable residue is odd. Consequently $G^2$ still has order divisible by two if $B$ is odd, and by four if $B$ is even. As $B$ is squarefree, $G^2$ cannot be a $B$th root of unity. This finishes the reflection argument uniformly.

## 5. Why a bound at every fixed multiplier would be weaker

If the prime exception list could vary arbitrarily with $M$, even a very short list for each multiplier might disqualify every prime somewhere. Here we first bound the **number of relevant exponent vectors** and then pay for every one of them. The power of $p$ in the allowed radical is chosen to leave a saving after paying that cost.

The [finite checks](audit_moving_prime.py) illustrate the local tests. They do not verify the asymptotic estimates. This proof uses the analytic and arithmetic inputs of the linked drafts. It has not been formalized in Lean. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, exposition and checks. No priority claim is made.
