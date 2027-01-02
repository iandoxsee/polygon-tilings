# Excluding one positive ordinary square by rounding both roots

[Exact primitive part](audit27.md) · [Signs](signs33.md) · [Independent audit](audit34.md) · [All corrections via S-integers](support34.md) · [Lean](Repeat34.lean) · [Combined implications](Isolate34.lean)

Use admissible integer Lucas coefficients, taking $P>0$ by symmetry. Let $\alpha,\beta$ solve $X^2-PX+Q=0$, ordered by decreasing modulus. Write $F_n=\Phi_n(\alpha,\beta)$ for the signed homogeneous cyclotomic factor. For $n>30$ the primitive part is $|F_n|/g$, where $g=\gcd(n,F_n)$ is one or a prime.

## Theorem on paper

Take $n=tr>30$, $t\ge3$, with every prime of $r$ dividing $t$. Put
$$
 d=\varphi(t)/2,\qquad D=\max(6,d),\qquad q=|Q|,\qquad u=32q^2+1.
$$
Then
$$
 \boxed{r\ge1024 D u^2\quad\Longrightarrow\quad F_n\ne m^2
        \text{ for every integer }m.}
$$
This is uniform in $P$ and polynomial in $q$. In particular it proves the odd-multiplicity rule whenever the sign is positive and $g=1$ in this range. One can set $t=\operatorname{rad}(n)$ unless that is two, in which case take four. Here $\operatorname{rad}$ denotes the product of distinct prime divisors.

There is also a version requiring no sign test or calculation of $g$. Suppose $n$ has at least two odd prime divisors and $n/p^{v_p(n)}>p+1$ at every prime divisor $p$. Then $g=1$ by the order argument in [the six displacements](free34.md). A negative square is impossible since, for an odd prime $p\mid n$ and $h=n/p^{v_p(n)}>2$, reduction of primitive labels gives $F_n\equiv F_h^{\varphi(p^{v_p(n)})}\equiv1\bmod p$. Every prime of a square root of $|F_n|$ is primitive and hence $\pm1\bmod n$, so its square would be $1\bmod p$. Thus the boxed condition proves a witness for **every admissible pair of the stated size** here.

The condition does not treat a general squarefree index, where $r=1$. The earlier [descent](effective-granville.md) shows why squarefree indices and a short list of minimal repeated indices are essential for the original goal.

## 1. Put the height into the exponents

The support hypothesis gives $\Phi_n(X,Y)=\Phi_t(X^r,Y^r)$ by comparing orders. Thus
$$
 F_n=\prod_i(V_r^2-s_i Q^r),\quad V_r=\alpha^r+\beta^r,\quad
 s_i=2+2\cos(2\pi i/t)
$$
with one $i$ per inverse pair of units modulo $t$. The trace is nonzero by nondegeneracy, and prime to $Q$ since $V_r\equiv P^r\bmod Q$. Put
$$
 x=|\alpha|,\quad y=|\beta|,\quad xy=q,\quad M=\max(V_r^2,q^r).
$$
Then $x\ge\sqrt2$ by $q\ge2$ or the direct quadratic formula when $q=1$. We have $x^{2r}/4\le M\le4x^{2r}$ by considering $(y/x)^r\ge1/4$ and its complement. In fact $M\ge2^r$ for $r\ge2$. This follows immediately for $q\ge2$, and for $q=1$ from $|P|\ge3$ at $Q=1$ or $|V_r|\ge\gamma^r-\gamma^{-r}$ at $Q=-1$, $\gamma=(1+\sqrt5)/2$. The latter lower bound divided by $2^{r/2}$ increases from a value greater than one at $r=2$.

## 2. The negative branch measures the larger root

Suppose $F_n=m^2$, $m>0$. Use only the full-set relation of [the sign argument](signs33.md) at input $(V_r,Q^r)$ and reference $(1,0)$. No square hypothesis on individual conjugates is involved. For clarity the power series is the rational series with constant term one for
$$
                   \sqrt{\prod_i(1-s_i X)}.
$$
At $X=Q^r/V_r^2$ compare the local series with $m/|V_r|^d$. The actual root is positive at infinity, so the real weight always goes to the plus sign, including the convention of assigning plus outside the comparison radius. Each $p\mid Q$ has one rational sign, since the series and the arithmetic root are rational over $\mathbb Q_p$.

Here are the precise parameters in the earlier proof. Use $L=uD$, $J=(2u-1)D$, $U=4$, $E=4$, $C=64^{24u+6}$. If $d<6$, one can still use $D=6$. There are $2L-\lceil d/2\rceil+2$ unknowns and $J$ equations over the rationals, with slack at least $D/2$. The same proof with rational integer coefficients uses an ordinary one-dimensional grid for each coefficient, and $d\le D$ in all the analytic bounds. All roots are distinct also for $t=3,4,6$. The height threshold holds since
$$
 2J\log(4C)< 500 D u^2 < r\log2\le\log M .
$$
For the first inequality use $u\ge2$, $\log64<4.2$, $\log4<1.4$.

Let $A$ be the product of the **full prime powers of $q$** assigned minus and set $B=q/A$. Then $A,B$ are coprime positive integers. Let $Z$ be the unnormalized negative mass, $W$ the total mass. Every $p\mid q$ contributes $r v_p(q)\log p$, except for a loss of $\log4$ at two if present. Since $r>2$ no such prime disappears. Thus
$$
 |Z-r\log A|\le2,\quad 0\le\log M-W\le2,\quad
 |2Z-W|\le W/u .
$$
Together with $|\log M-2r\log x|\le2$ and $r\ge12u$ this gives
$$
 u|\log A-\log x|\le\log x+1 .
$$
See [Repeat34.row](Repeat34.lean). This step needs the actual sign at infinity. Allowing an uncontrolled real sign could reverse the roles of the two parts in the final expansion.

## 3. Uniform rounding, even if P is unbounded

Put $\delta=|\log A-\log x|=|\log B-\log y|$. Then
$$
 (u-1)\delta\le\log A+1\le q,\qquad 32q\delta\le1.
$$
In particular $x\le2q$ since $x-A\le x\delta$ by $\log z\le z-1$. Using this inequality in both directions gives
$$
                   |A-x|\le1/8,\qquad |B-y|\le1/8 .
$$
These implications are combined in [Isolate34.pair](Isolate34.lean).

For nonreal roots, $x=y$ forces $A=B$, contrary to coprimality since $q\ge2$. For real roots, $P=x+e y$ with $e=\operatorname{sign}Q$. The integer $A+e B$ is within $1/4$ of $P$ and hence equal to it. Also $AB=xy$. Therefore the roots are integers $a=A$ and $b=e B$, in that order. Indeed the only possible swap for positive $Q$ would put distinct integers within $1/8$ of each other. In particular $2\le a\le q$ and $1\le|b|<a$.

## 4. The forced sign kills the integer-root case

Write $f(X)=\Phi_t(1,X)$ and $\sqrt f=\sum c_j X^j$ with constant term one. Then $4^jc_j\in\mathbb Z$. Set $z=(b/a)^r$ and
$$
                     E_0=4^d m-4^d a^{rd}\sum_{j=0}^d c_j z^j\in\mathbb Z .
$$
At every $p\mid b$ the arithmetic root was assigned **plus**. The power series used there agrees after substitution with the branch $a^{rd}\sqrt{f(z)}$, since
$$
       f(z)=(1+z)^{2d}\prod_i(1-s_i z/(1+z)^2)
$$
and the two formal roots with constant term one coincide. The series converge, including at two, and $V_r=a^r+b^r$ is positive. The omitted terms at each such prime have valuation at least $rd v_p(b)$ after multiplication by $4^d$. At two use $jr v_2(b)-2(j-d)\ge rd v_2(b)$ for $j>d$. Consequently $|b|^{rd}\mid E_0$.

At infinity $|z|\le e^{-r/a}$ and $r/a\ge 10d$. On $|X|=1/2$ the analytic root has modulus at most $(3/2)^d$ by the primitive-root product. Cauchy's coefficient estimate and $|z|\le1/4$ give
$$
                 |E_0|/|b|^{rd}\le 4\cdot12^d|z|<1 .
$$
Hence $E_0=0$. This also works for $|b|=1$. The nonzero polynomial
$$
          G(X)=\left(4^d\sum_{j=0}^d c_jX^j\right)^2-16^d f(X)
$$
would now have rational root $z$ in lowest terms with denominator $a^r$. The polynomial is integral and nonzero by the simple roots of $f$. Cauchy's estimate gives coefficient bound $(d+1)144^d+64^d<2^{10d}$, strictly below $a^r$. This contradicts divisibility of the leading coefficient by $a^r$. See [Isolate34.integral](Isolate34.lean).

## A related bound that still works at squarefree indices

There is a useful tradeoff even at $r=1$. Put $d=\varphi(n)/2$ and $M=\max(P^2,q)$. For each integer $v\ge2$ the same full-set row at $(P,Q)$ gives
$$
         F_n=m^2\quad\Longrightarrow\quad
         M\le\max\{e^{500dv^2},\,4q^{2v/(v-1)}\}.
$$
In fact, above the first threshold the negative mass is at least $(1-1/v)(\log M-\log4)/2$ but can be at most $\log q$, since the real place is positive. No precision or rounding step is used here. Thus, when $q$ is fixed, the ordinary equation is excluded uniformly for all $P$ above an explicit bound singly exponential in $d$. This improves the scale of the [general coefficient box](finite-box.md) for this branch, leaving a potentially large interval of comparable coefficients.

## Verification boundary

The earlier auxiliary polynomial and analytic estimates are paper inputs. The two new Lean modules verify the mass-to-log estimate, uniform precision and rounding, identification of the integer roots, equal-modulus contradiction and final integer divisibility implications. [repeat34.py](repeat34.py) independently checks the signed substitution and the residual polynomial and tail inequalities in exact arithmetic. It tests the tail at integer powers directly without assuming a square. These checks are not an end-to-end formalization of the theorem.
