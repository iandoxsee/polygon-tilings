# Three trace roots and an effective bound with varying coefficients

**Proposed theorem.** Fix the allowed prime factors of the index and of $Q$. For **all coprime nondegenerate Lucas and Lehmer sequences together**, there are effectively only finitely many exceptions with $\varphi(n)\ge6$. The exponents in $n$ and $Q$ are unrestricted. Here an exception means that no prime away from the discriminant first appears to odd order, with the conventions below. We also obtain a bound allowing both prime sets to grow.

![Three trace roots chosen from twelve at conductor 35.](trace-height.svg)

Our [smooth-index argument](../../smooth/smooth.md) allows arbitrary prime factors of $Q$ at different thresholds and uses Faltings for finiteness. The present result has an effective bound, at the cost of tracking the primes of $Q$. This argument and the [large-prime argument](free-prime.md) share a height theorem. Here we use a rational trace, avoiding discriminants of the varying characteristic fields.

## The inequality

Write $A=P^2$ in the Lucas case and $A=(\alpha+\beta)^2$ in the Lehmer case. Let $A,Q$ be coprime nonzero integers, $\alpha\beta=Q$, $\gamma=\alpha/\beta$ of infinite order. Use the Lucas and Lehmer normalizations in [§2](free-prime.md#2-transfer-to-lucas-and-lehmer-sequences). Write $h$ for absolute logarithmic height. Put $R=\operatorname{rad}(|Q|)$ with $\operatorname{rad}(1)=1$.

Write $n=rt$ with $d=\varphi(r)\ge6$. Define the integer $B=\Phi_r(\alpha^t,\beta^t)$ by the homogeneous cyclotomic polynomial, and
$$
 K=\prod_{\substack{\ell\nmid 2rQ\\ v_\ell(B)\ {\rm odd}}}\ell,\qquad T=\log(2rR).
$$
Here and below $\ell$ ranges over rational primes. Then
$$
 \boxed{\log(n h(\gamma))\le 500000\,dT+648\log K.} \tag{1}
$$
The constants favor simplicity. The idea is that three linear factors are enough for a cubic equation. A large prime dividing $K$ contributes to the discriminant cost only three times, regardless of how many trace roots there are.

## The curve and its discriminant

Take $\zeta$ primitive of order $r$, $E=\mathbb Q(\zeta+\zeta^{-1})$ and let $\xi_i=\zeta^i+\zeta^{-i}$ for one representative of each pair of opposite units modulo $r$. These are the $d/2$ distinct conjugates of $\xi_1$. Put $C(X)=\prod_i (X-\xi_i)\in\mathbb Z[X]$ and $x=\gamma^t+\gamma^{-t}$. Pairing inverse roots gives
$$
 B=Q^{td/2}C(x).
$$
Indeed each pair contributes $Q^t(x-\xi_i)$. Since $\gamma+\gamma^{-1}=A/Q-2$, the trace recurrence gives $Q^t x\in\mathbb Z$. In particular $B$ is integral and nonzero.

Choose any three distinct trace roots and put $f(X)=\prod_{j=1}^3(X-\xi_{i_j})$, $a=f(x)$, $F=E(\sqrt a)$. At a prime of $E$ over $\ell\nmid2rQ$, the trace roots remain distinct. To see this, work in the full cyclotomic field. Reduction preserves the order of $\zeta$, and equal sums of a unit and its inverse identify the same inverse pair. Since $\ell$ is unramified, a positive valuation of $a$ must equal $v_\ell(B)$. All other factors of $C(x)$ are units there. Crucially
$$
 N_{E/\mathbb Q}(a)=C(x)^3 .
$$
Each of the three linear factors has this norm with exponent one. Thus for $\ell\mid B$ outside $2rQ$ the residue degrees of primes contributing to $a$ sum to exactly three, by taking valuations of the norm.

At any prime ideal $\mathfrak p$ of $E$, multiply $a$ by a local square so that its valuation is 0 or 1. The discriminant of the quadratic order then bounds the relative discriminant exponent by $2v_{\mathfrak p}(2)+(v_{\mathfrak p}(a)\bmod 2)$. This works at denominator primes and at 2, and also bounds the trivial extension. The tower formula and $|\operatorname{disc} E|\le r^{d/2}$ from the full cyclotomic field therefore give
$$
 \log|\operatorname{disc} F|
 \le d\log r+\tfrac d2(\log4+T)+3\log K
 \le \tfrac32 dT+3\log K . \tag{2}
$$

## Counting the places in the height estimate

Take $S$ to be the infinite places of $F$ and those above $Q$. Set $s=|S|$, $w=\omega(R)$, and let $Q_S$ be the product of the norms of the finite primes in $S$. We have $[F:\mathbb Q]\le d$, $\log Q_S\le d\log R$ and $s\le d(1+w)$.

For $\ell\mid Q$ write $r=\ell^v m$ with $\ell\nmid m$. In the full cyclotomic field the ramification index and residue degree are $e=\varphi(\ell^v)$ and $g=\operatorname{ord}_m(\ell)$, with $g=1$ if $m=1$. Thus $v\le e$, $\log m\le g\log\ell$ and $\log r\le2eg\log\ell$. At most $2d/(eg)$ primes in $F$ lie over $\ell$, by first counting in the full cyclotomic field, restricting to $E$, then extending to $F$. Consequently $s\log r\le d(\log r+4\log R)$. Using $w\log(1+w)\le2\log R$ by pairing factors of $(w+1)!\le R$ gives
$$
 s\log(12s)\le s\log r + d(1+w)\log(12(1+w))\le24dT .
$$

The equation $y^2=f(x)$ holds in $S$-integers, since $Q^t x$ is integral and $a$ is $S$-integral. The cubic is separable, and the joint coefficient height is at most $\log12$ by the triangle inequality at each embedding and integrality elsewhere. Apply [Bérczes–Evertse–Győry, Theorem 2.2, (2.6)](https://arxiv.org/abs/1301.7168) to obtain
$$
 h(x)\le \exp\big(17172\,s\log(12s)+216\log|\operatorname{disc} F|
 +540\log Q_S +4050d\log12\big).
$$
The equation $z^2-xz+1=0$ at $z=\gamma^t$ gives $t h(\gamma)\le h(x)+\log2$ by the root bound locally. Combining with (2) and $n=rt$ proves (1), with room in the constant for $\log(2r)$.

## Consequences for witnesses

Choose $r\mid n$ with the same prime support as $n$. Then $\Phi_r(X^t)=\Phi_n(X)$ by comparing the orders of their roots. Every prime counted by $K$ has reduced ratio of order $n$, since it avoids $nQ$. In particular $n>2$ excludes a repeated root and a vanishing root sum modulo that prime. This gives first occurrence and the valuation in the term equals that in $B$, by the cyclotomic factorization. For the Lehmer normalization, neither denominator can vanish. An exception therefore forces $K=1$.

For $\varphi(n)\ge6$, start with $r=\operatorname{rad}(n)$. If necessary, multiply by primes of $n$ while staying a divisor of $n$ until $\varphi(r)\ge6$. In that case every prime involved is at most 5 and each step multiplies the totient by the prime added, so $\varphi(r)\le20$ and $r\le 20\operatorname{rad}(n)$. This handles low radicals, including powers of 2.

The primitive polynomial $QZ^2-(A-2Q)Z+Q$ has logarithmic Mahler measure $2h(\gamma)$ by the product formula, also when it splits over the rationals. Hence $2h(\gamma)\ge\log|Q|$. For $|Q|=1$ the integral trace has absolute value at least 3 by nontorsion, so $h(\gamma)\ge(\log2)/2$ holds uniformly. A height bound bounds $Q$ and $A$, for example $|A-2Q|\le2\exp(2h(\gamma))$.

Thus (1) effectively bounds $n,A,Q$ at an exception when the two prime supports are fixed. More generally a failure requires
$$
 \log n\ll\varphi(\operatorname{rad}n)
 \log(2\operatorname{rad}(n)\operatorname{rad}(|Q|))
$$
with an absolute effective constant. This leaves the general large-radical case open. The [checks](audit_height.py) test the algebraic identities, without certifying the height theorem or the analytic estimates in Lean.

Ian Doxsee used Astra 6.3 extensively in this project. ChatGPT and Codex assisted with the mathematics, verification and writing. Research draft awaiting external review. No priority claim is made.
