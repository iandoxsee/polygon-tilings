# The integer part of a returning angle

**Proof draft for review.** This strengthens [the divisor argument](divisor-angle.md#4-a-bound-on-the-exponent-of-the-returning-prime). We remove the condition on gaps between the divisors of $R$, add tests at both neighbors of **every odd prime dividing the earlier index**, and give a separate test that needs no long chain.

Let $P,Q$ be nonzero coprime integers with $P^2<4Q$ and nontorsion root ratio. Replace $P$ by $|P|$ and write $\alpha,\beta=\sqrt Q\exp(\pm i\theta)$ with $0<\theta<\pi/2$. Let $U_j=(\alpha^j-\beta^j)/(\alpha-\beta)$ and $V_j=\alpha^j+\beta^j$. Suppose a prime $q\equiv7\bmod8$ outside $Q(P^2-4Q)$ first divides $U$ at $H>2$. Take $n=Hq^b$, $b\ge2$. Assume
$$
 C=\Phi_n(\alpha,\beta)\equiv1\pmod4.
$$
The [initial congruences](divisor-angle.md#1-what-the-returning-prime-sees) give convenient sufficient conditions. A witness at $n$ is a prime outside the discriminant that first divides $U$ at $n$ and occurs there to odd valuation.

## The result

Assume no witness. Then $R=(q+1)/(2H)$ is a positive integer. Write $H\theta=a\pi+\delta$, $|\delta|<\pi/2$. To specify the tests, take all
$$
 s\mid H/\operatorname{rad}(H),\qquad h=H/s>2.
$$
Form a set $D$ by including $s d$ for positive integers $d$ in either case below.

* $2d$ divides $q-1$ or $q+1$, and $h\nmid 2d$.
* $2d$ divides $p-1$ or $p+1$ for some odd prime $p\mid H$.

For each $s$ choose $B_s\mid sR$ whose consecutive divisors have ratios at most four. One is always available. Let $L$ be the largest endpoint of an increasing chain in $D$ starting at one and with each next entry at most three times its predecessor. The one-entry chain is allowed.

**First test.** If for any allowed $s$
$$
 qs+2L\le8B_s L, \tag{1}
$$
then
$$
 q^{b-1}|\delta|<\frac{\pi}{2sR}. \tag{2}
$$
Thus even with $B_1=1$ the bound follows when $6L\ge q$. This need not require any small gaps among divisors of $R$.

**Second test.** Section 4 gives an independent way to deduce (2) with $s=1$. Both tests depend only on $H,q$ and are finite. Once (2) holds, the nonzero fixed value $|\delta|$ gives an explicit bound on failing exponents.

![Successive screens on 3,163 pairs of a prime and a candidate earlier index.](return-digits.svg)

The reason the first test works is that a large gap in the divisors leaves an unknown even integer in the angle calculation. The signs determine the direction of the remainder. Across consecutive samples the two even integers have to be opposites but the remainders point the same way, so both integers must vanish.

## 1. Extra tests from the earlier index

Under failure [the original argument, §§1–2](divisor-angle.md#1-what-the-returning-prime-sees) gives $C=-qY^2$, $H\mid(q+1)/2$ and Frobenius at $q$ interchanging the roots. In particular $q$ exceeds every prime of $H$. For any allowed $s$ and $0\le i<b$ sample at stride $t=s q^i$. The roots $A=\alpha^t$, $B=\beta^t$ have integral coprime trace and product, and
$$
 \Phi_{h q^{b-i}}(A,B)=C.
$$
Indeed every prime of $t$ still divides the new index. At $q$ their ratio $g=A/B$ has order $h$. Their discriminant is $(P^2-4Q)U_t^2$. Thus the same residue calculation applies to these roots. It only needs the displayed value of the cyclotomic factor and the order at $q$, with no sign restriction on the new trace.

We claim that for every $u\in D$ the prime factors of $U_{u q^i}$ and $V_{u q^i}$ are all quadratic residues modulo $q$. Put $u=sd$. The extra factor $U_t$ in $U_{dt}$ is covered by the sampled discriminant. At two use $(2/q)=1$. At an odd prime $\ell$ of the sampled terms the product $AB$ is nonzero and the order of $g$ divides $2d$. In the first case defining $D$ this order differs from $h$ and divides a neighbor of $q$, so [the residue test](divisor-angle.md#2-both-signs-at-every-divisor) applies.

In the second case $h$ is divisible by $p$ since sampling retained the full prime support, so $h\nmid 2d$ and $\ell\ne q$. Put $m=\operatorname{rad}(h q)$, $z=g^{h q^{b-i}/m}$. The order of $z$ divides $p-1$ or $p+1$. Thus
$$
 C=B^{\varphi(h q^{b-i})}\,
 \frac{\Phi_{m/p}(z^p)}{\Phi_{m/p}(z)}.
$$
The denominator cannot vanish. Its reduced roots have order divisible by $q$ since $\ell\ne q$, while $p+1<q$. If $z^p=z$ the quotient is one. If $z^p=z^{-1}$ it is $z^{-\varphi(m/p)}$. In either case it equals $z^{\varphi(m)/2}$ since $\varphi(m/p)$ is even. Hence $C=(AB)^{\varphi(h q^{b-i})/2}$ in the residue field. This is a nonzero square in the prime field since $4\mid\varphi(h q^{b-i})$. Quadratic reciprocity gives $(\ell/q)=(-q/\ell)=1$.

## 2. The small remainder

Write
$$
 H q^i\theta=a_i\pi+\delta_i,\quad |\delta_i|<\pi/2,\qquad 0\le i<b .
$$
The angle ratio is irrational, so there are no endpoint ambiguities. At $q$ the common $h$th power of the sampled roots is $W=\alpha^H=\beta^H$, since it is fixed by Frobenius. By [the two signs at divisors](divisor-angle.md#2-both-signs-at-every-divisor), $(-1)^{a_i}=(W/q)$ is independent of $i$. For every $r\mid sR$,
$$
 \cos(r\delta_i)>0,\qquad \sin(r\delta_i)/\sin\delta_i>0. \tag{3}
$$
These are the tests with $V_{rHq^i}$ and $U_{rHq^i}/U_{Hq^i}$, equally valid for the unnormalized angle $t\theta$.

For a fixed $s$, put
$$
 sR\delta_i/\pi=v_i+x_i,\qquad v_i\in2\mathbb Z,\quad |x_i|<1/2.
$$
Equation (3) with $r=sR$ makes this possible and forces $x_i$ to have the sign of $\delta_i$. In particular $v_i$ is zero or has that same sign, and $|v_i|<sR/2$.

In fact $2B_s\mid v_i$. Apply (3) first with $r=sR/B_s$ and write $r\delta_i/\pi=2m_i+y_i$ with $|y_i|<1/2$ of the same sign as $\delta_i$. For each $d\mid B_s$, (3) at $rd$ puts $d|y_i|$ in $(0,1/2)$ modulo two. In increasing order of the divisors it cannot reach two, since the step ratios are at most four. Thus $|B_s y_i|<1/2$ and $v_i=2B_s m_i$.

## 3. A jump of size zero

For $i<b-1$ define
$$
 J_i=q x_i-x_{i+1}.
$$
The equality $q\delta_i-\delta_{i+1}=(a_{i+1}-qa_i)\pi$ and the common parity show that
$$
 J_i\in2B_s\mathbb Z,\qquad J_i\equiv v_i+v_{i+1}\pmod{2sR}. \tag{4}
$$
If $J_i=0$, then $v_{i+1}=-v_i$ by their size bound. Since $x_{i+1}=q x_i$ the signs established above force both $v_i,v_{i+1}$ to vanish. Consequently $\delta_{i+1}=q\delta_i$.

To bound the jumps, write $z_i$ for the small remainder of §2 at $s=1$. For $u\in D$, the two integers $U_{u q^i},V_{u q^i}$ have signs equal to their Legendre symbols at $q$ by §1. Their reductions are $(-1)^i U_u,V_u$ respectively by Frobenius. As $(-1/q)=-1$, the angles $u q^{i+1}\theta$ and $-u q^i\theta$ lie in the same open quadrant. Writing $\|\cdot\|$ for distance to the nearest integer, we have
$$
 \|u z_i\|<1/4\qquad (u\in D,\ i<b-1)
$$
since $(q+1)q^i\theta/(2\pi)\equiv z_i\bmod1$. Starting with $|z_i|<1/2$, the test at one and a chain of ratios at most three give $|z_i|<1/(4L)$. Indeed a number of absolute value less than $3/4$ cannot be within $1/4$ of a nonzero integer.

Under (1) we have $s\le2L$. To see this, $B_s\le sR$ gives $L>q/(8R)$ and $s\le H/3=(q+1)/(6R)<q/(4R)$ since $q>2$. Hence $|s z_i|<1/2$, so $x_i=s z_i$ for $i<b-1$ by uniqueness of the remainder. Now
$$
 |J_i|< qs/(4L)+1/2\le2B_s .
$$
Equation (4) makes every jump zero. Iteration gives (2), since $v_{b-1}=0$.

## 4. A test without a long chain

Take $s=1$, $B=B_1$. Form the finite list
$$
 E=\{0\le v<R/2:\ 2B\mid v,\quad
 2(v\bmod 2d)<d\text{ for all }d\mid R\}.
$$
At $s=1$ each $|v_i|$ belongs to this list. Indeed apply (3) to $r=R/d$ to see that $|v_i|+|x_i|$ reduced modulo $2d$ is in $(0,d/2)$. Removing $|x_i|<1/2$ leaves a nonnegative residue strictly below $d/2$.

If no positive integer $J$ satisfies **all** of
$$
 \begin{aligned}
 &2B\mid J,\qquad J<q/(4L)+1/2,\\
 &J\equiv v\pm w\pmod{2R}\quad\text{or}\quad -J\equiv v\pm w\pmod{2R}\quad(v,w\in E),\\
 &4\operatorname{dist}(dJ,q\mathbb Z)<q+2d\qquad(d\in D),
 \end{aligned} \tag{5}
$$
then (2) follows with $s=1$. Indeed $|J_i|$ for any nonzero jump passes the first two lines by the preceding arguments. It passes the last line since $\|d x_i\|<1/4$ and $|x_{i+1}|<1/2$.

A weaker conclusion is available if $b\ge3$. For $i\le b-3$ we know $|x_{i+1}|<1/(4L)$ too. Replace $1/2$ by $1/(4L)$ in the first line of (5), and $2d$ by $d/L$ in the last. If the list becomes empty, every jump except possibly the last vanishes and
$$
 q^{b-2}|\delta|<\frac{\pi}{4RL}.
$$
These criteria remain valid using just $L=1$. They leave open cases with admissible jumps. In fact the [fixed-list construction](finite-tests.md) produces actual Lucas sequences imitating a nonzero jump for an arbitrarily long finite time, even after imposing any prescribed finite list of local square tests.

## Examples and scope

At $q=167,H=12$ we have $R=7$ with a gap larger than four. Yet $L=83$ already using the neighbors of $q$, so (1) works with $s=B_1=1$. For $q=887,H=111$ we have $R=4$. The original chain stops at 12. The neighbor $37+1$ supplies 19, allowing a jump to 37 and a chain long enough for (1).

Run `python3 -B audit_return_digits.py` with SymPy. It checks the interval calculations and counts the pairs in the figure. These are pairs of integers $q,H$ satisfying the numerical divisibility conditions. The computation makes no assertion that they are all realized as first occurrences, or that larger pairs behave similarly. In particular the argument still needs a return, the initial congruence and a successful test. No priority or Lean verification is claimed.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and exposition.
