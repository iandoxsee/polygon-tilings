# Shorter finite identities for the interval argument

This optional companion to [the unrestricted reduction](bridge.md) gives the projective comparison by counting odd integers. It also gives a direct affine reduction by removing one prime at a time. The path and modular arguments remain separate.

Let $m$ be odd with at least two distinct primes. A pair $(c,d)$ is primitive when $(c,d,m)=1$. Write $A(x)=((x))$, $C(x)=\cot(\pi x)$, with both zero at integers. Use the centered remainder $z_v$ and $B_m$ from the reduction. For any divisor $v$ of $m$, define the unrestricted sum
$$
 U_v(c,d)=-\sum_{0<i<v/2}A(ci/v)\,z_v(di).
$$

## Parity without a permutation congruence

Put $e(v)=[v\equiv\pm3\bmod8]$. This bit is additive under multiplication of odd integers, by the four residues modulo eight. We have
$$
 2U_v(c,d)\equiv e\left(\frac{v}{(cd,v)}\right)\pmod2.
$$
Indeed $2A(ci/v)$ reduces to 1 for $v\nmid ci$ and 0 otherwise. First sum $z_v(di)$ over the whole half interval. With $g=(d,v)$, the centered representatives at level $v/g$ arise with odd multiplicity $g$ and odd scaling $g$, if both signs are counted before pairing. The zero term makes no contribution. Thus we need only count odd integers from 1 through $(v/g-1)/2$. Their parity is $e(v/g)$. The omitted indices with $v\mid ci$ have the form $i=(v/h)j$ with $h=(v,c)$ and $0<j<h/2$. As $d$ is prime to $h$, their contribution has parity $e(h)$. Since $g,h$ are coprime, the claimed formula follows.

## Two weights on the same sum

Define
$$
 T_m(c,d)=\varphi(m)/4+\tfrac14\sum_{i\bmod m}^* C(ci/m) C(di/m),\qquad
 B'_m(c,d)=\tfrac12(T_m(c,d)-T_m(c,2d)).
$$
Then
$$
 B_m=\sum_{v\mid m}\mu(m/v)(m/v) U_v,\qquad
 B'_m=\sum_{v\mid m}\mu(m/v)U_v.
$$
The first identity is inclusion and exclusion in the centered sum. For the second, use the finite Fourier transform
$\sum_{x\bmod v} A(x/v)\exp(2\pi i tx/v)=-i C(t/v)/2$
from the geometric sum. The sum of the product $A(cx/v)A(dx/v)$ over $x$ selects frequencies $(r,s)$ satisfying $cr+ds=0\bmod v$. These are precisely $(dt,-ct)$, each once, because primitivity makes the map onto residues $(r,s)\mapsto cr+ds$ surjective and $t\mapsto(dt,-ct)$ injective. Hence
$$
 v\sum_{x\bmod v} A(cx/v)A(dx/v)=\tfrac14\sum_{t\bmod v}C(ct/v)C(dt/v).
$$
Take the half difference under doubling $d$, then apply inclusion and exclusion. This proof allows either coordinate to be a nonunit.

In the two divisor sums each contributing $v$ is obtained from $m$ by dropping the exponent of each prime $p$ by a bit $x_p$. The bit $e(v/(cd,v))$ is affine in those bits. Its coefficient at $x_p$ is $e(p)[p^{v_p(m)}\nmid cd]$. Summing an affine function over at least two independent bits gives zero modulo two. Thus both $B_m,B'_m$ have odd denominators. For their difference the extra multiplier $(m/v-1)/2$ reduces to $\sum_p [p\equiv3\bmod4]x_p$. Summing the product over all choices gives zero for three or more primes. For two primes $p,r$ it gives
$$
 [r\equiv3\bmod4]e(p)[p^{v_p(m)}\nmid cd]+
 [p\equiv3\bmod4]e(r)[r^{v_r(m)}\nmid cd].
$$
This is the correction used in the [unrestricted reduction](bridge.md). In particular both corrections at $m$ and $m/3$ agree for $9\mid m$ and $3\nmid cd$.

## Moving a prime from one entry to the other

Suppose $m=pL$ with $(p,L)=1$ and $p\mid d$. Adjust the representative so $d=pD$ with $p\nmid D$. Let $c'$ be zero modulo $p$ and equal to $c$ modulo $L$. Then
$$
 B_m(c,pD)=-B_m(c',D).
$$
To prove this, use $D_m$ as in the reduction. Group units by their residues at level $L$. Summing $A(ci/m)$ over all $p$ lifts gives $A(ci/L)$, and the one removed lift divisible by $p$ contributes $A((c/p)i/L)$ with division modulo $L$. Consequently
$$
 D_m(c,pD)=p(D_L(c,D)-D_L(c/p,D)).
$$
Interchanging the two entries gives
$D_m(c',D)=p(D_L(c/p,D)-D_L(c/p,D/p))$.
The last term equals $D_L(c,D)$ by unit scaling. The same calculation works with $D$ doubled, proving the claim.

When $m$ is squarefree, move all primes of $(d,m)$ this way and divide by the remaining unit in the second entry. The first entry becomes an affine argument $t$ with $(t,m)=(cd,m)$. Doubling or tripling $c$ by a unit multiplies $t$ by that unit. The correction is unchanged because the prime divisibility pattern is preserved. For $m=3^b n$ with $b\ge2$, $n$ squarefree and prime to 3, the same procedure on $3\nmid cd$ works simultaneously at $m,m/3$. The smaller affine argument is the reduction of the larger one.

## The four terms

For completeness, set $j(c,d)=B'_m(c,d)\bmod2$. It is invariant under simultaneous unit scaling and separate negation, and satisfies $j(d,c)=j(2c,d)$ by symmetry and scaling. It vanishes on the axes and at $(1,1)$, since directly summing $U_v(1,1)$ gives $(v^2-1)/48$, and
$$
 B'_m(1,1)=m^2\prod_{p\mid m}(1-p^{-2})/48
$$
is even. The identity
$$
 j(c,d)+j(d,c)+j(c-d,d)+j(c-d,c)=0
$$
follows by the cotangent calculation of [PS §4](PS.pdf). Here is the calculation in one line. For a unit $i$ set $x=ci/m,y=di/m$ and $a=C(x),b=C(y),w=C(x-y),s=C(2x),t=C(2y)$. If $c,d,c-d$ are nonzero modulo $m$, then $a,b,b-a$ are nonzero as $m$ is odd. Substitution of $w=(ab+1)/(b-a)$, $s=(a^2-1)/(2a)$ and $t=(b^2-1)/(2b)$ gives
$$
 2ab+w(b-a)-at-bs-w(t-s)=2(ab-st).
$$
Summing over units makes the right side zero by doubling. The left side sums to eight times $B'_m(c,d)+B'_m(d,c)+B'_m(c-d,d)-B'_m(c-d,c)$. Reduce the resulting exact identity modulo two. The zero cases follow from vanishing at the axes and at $(1,1)$.

The [exact check](first-principles.py) covers [82,752 primitive pairs](first-principles.txt) at composite levels through 100 with at least two distinct primes. It checks the two arithmetic weights, the correction, the four-term identity and 18,688 moves of primes between entries. The analytic Fourier transform is a proof step and is outside the finite computation.

These are working arguments for independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the calculations, checks and writing.
