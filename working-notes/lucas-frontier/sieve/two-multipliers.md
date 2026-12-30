# Two small integers can settle every exponent at a returning prime

**Proof draft for independent review.** Take coprime nonzero integers $P,Q$ with $P^2<4Q$ and nontorsion root ratio. Write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Suppose an odd prime $q$ outside $Q(P^2-4Q)$ divides $U_H$ for the first time, where $H\ge5$ is odd. Write
$$
                   \delta=\frac1\pi\arcsin\frac{|P|}{2\sqrt Q}.
$$
Find two **even**, possibly negative integers $s_1,s_2$ congruent to $1\bmod H$, neither $0$ nor $-1\bmod q$, with opposite Legendre symbols modulo $q$. If
$$
                 \delta\max(|s_1|,|s_2|)<1/6 ,
$$
then **every** $Hq^b$ with $b\ge1$ has a prime outside the discriminant first dividing there to odd order. No support bound, coefficient parity assumption or asymptotic threshold is used.

**Example beyond the auxiliary-prime tests.** Take $P=1,\ q=46489$. For every positive $Q$ in any of the six classes
$$
              Q\equiv1907,5330,29947,33047,33307,35950\pmod{46489}
$$
we obtain the conclusion at every $13\cdot46489^b$, $b\ge1$. Indeed these are precisely the classes giving first index 13, by recurrence or by taking $Q=g/(1+g)^2$ for the twelve elements of order 13. The least possible $Q$ exceeds 1600, so the root ratio has nonintegral rational trace and
$$
 1/(2\sqrt Q)<1/80<\sin(\pi/228)
$$
by $\sin(1/76)\ge1/76-1/(6\cdot76^3)$. Take $s_1=-12,s_2=-38$. They give symbols $+1,-1$ respectively. The [finite check](audit_retained.py) also tries every odd prime below $q$ in the relaxed [neighbor product test](neighbor-compression.md#3-why-searching-all-auxiliary-primes-still-cannot-suffice). None detects this example. The comparison concerns those particular tests.

![Two integer multipliers send the same short interval into the first sixth.](two-multipliers.svg)

## Why it works

Let $D=Hq^b$. The order calculation gives $H\mid q\pm1$, hence $q>H$ (the odd divisor $H$ of an even neighbor is at most half that neighbor). If there is no witness, the [valuation argument](return-rank.md#1-locate-the-old-factor) gives valuation one at $q$ in $C_D$ and all other odd valuations even. At conductor $D$ the prefix $F$ of [the five-interval argument](power-centers.md#1-one-normalization-for-all-coefficients) ends at $D(1/2-\delta)$. Put $S=1+F$ over the binary field. For either multiplier $s$ and every $j$ in $S$,
$$
              |sj|_D/D \le |s|(1/2-j/D)<1/6.
$$
Here $j$ is the representative on the positive half, and evenness makes $sD/2$ a multiple of $D$. In particular $F(sj)=1$, since $1/2-\delta>1/6$. Every nonconstant reference prefix at a third or sixth also takes value one. The two mixed counts $\langle S,W_s\rangle$ therefore agree. For odd $Q$ or $4\mid Q$ this contradicts the [inertia comparison](power-centers.md#2-isolating-the-short-interval) immediately. This finite argument also works with empty $S$.

## Why twice-odd coefficients work too

When $Q\equiv2\bmod4$, keep $Z=P^2-2Q-Q\xi$ with $\xi=\zeta_D+\zeta_D^{-1}$. Its signs give $F$ up to complement. It is congruent to $1+2\xi$ modulo four. We check the only extra symbols in the reciprocity comparison.

Over a finite unramified extension of the 2-adics the Hilbert symbol of $1+2x,1+2y$ has bit $\operatorname{Tr}(\bar x\bar y)$ to the binary field, for integral $x,y$. Indeed, for $\bar x=0$ the quadratic algebra is split or unramified. Otherwise $\lambda=\sqrt{1+2x}-1$ has Eisenstein polynomial $X^2+2X-2x$. Every integral unit of norm $1\bmod2$ is $a(1+c\lambda)$ with $a\equiv1\bmod2$ by reduction, since the integral basis is $1,\lambda$. Its norm modulo four is $1-2(c+xc^2)$. Thus the target is a norm modulo four precisely when $\bar x\bar y$ is in the image of $z\mapsto z+z^2$, the trace-zero subspace. Units one modulo four pair trivially with all units by the unramified case and symmetry, so this suffices.

The sum of the bits at two for $Z$ paired with $\sigma_s Z$ is therefore
$$
 \operatorname{Tr}_{\mathbb Q(\xi)/\mathbb Q}(\xi\,\sigma_s\xi)
             =c_D(1-s)+c_D(1+s)\pmod2,
$$
where $c_D(v)$ sums $\zeta_D^{iv}$ over unit residues $i$. This follows by expanding the product over opposite pairs. The real field is unramified at two and reduction of the trace sums the residue traces. By CRT the sums factor over $H,q^b$. The first term vanishes modulo two since $H\mid1-s$ and $\varphi(H)$ is even. In the second, $1+s$ is prime to $D$, so $c_D(1+s)=\mu(D)$ by inclusion-exclusion. Therefore **the dyadic contribution is identical** for the two multipliers.

For precision pair $Z$ with $\sigma_{s_1} Z/\sigma_{s_2} Z$. Both automorphisms are in inertia at $q$ and preserve each place over $q$. At the unique place with odd valuation the quotient reduces to $s_1/s_2$ by the uniformizer calculation, giving the nontrivial symbol. All other odd places contribute trivially, and the dyadic bits just cancelled. The real contribution is the difference of the two autocorrelations of $F$, equal to the difference of the two mixed counts because the translated weights agree. That difference is zero, contradicting reciprocity.

This is a sufficient criterion. The angular hypothesis may fail and searching for multipliers alone cannot guarantee it. [TwoMultipliers.lean](TwoMultipliers.lean) checks the finite count, cancellation and final implication under the explicit reciprocity input, including a sufficient bound $Q>1444$ in this example. [Axiom report](two-multipliers-lean.txt). The field arithmetic establishing that input is outside the formalization. The [period argument](period-switch.md) removes this angle condition at 46489. No priority is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics and checks.
