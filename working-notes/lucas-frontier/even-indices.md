# Even indices for the quarter-interval argument

**Proof draft.** Suppose $4\mid P$, $Q=H^2$ is an odd square, $\gcd(P,H)=1$ and $|P|>2|H|$. We propose a witness at **every even $n\ge4$**. Together with [the odd-index argument](even/all-odd.md), this gives every $n\ge4$ for this family. A witness means a prime away from $P^2-4Q$ occurring first at $n$ to odd exponent in $U_{j+2}=PU_{j+1}-QU_j$ with $U_0=0,U_1=1$.

This note uses the [base paper](../fibonacci/unrestricted.md), especially the unweighted equation (10) and the bounded-denominator argument in Appendix A. The proof is on paper. The new [Lean obstruction](../lean/FirstPrimes/QuarterObstruction.lean) applies at the odd squarefree composite levels reached in §2. See the [audit](review/even.md) for the correction to the original dyadic argument.

Choose signs so $P>0$ and $H\equiv1\bmod4$. Write $M=2n=2^b d$ with $d$ odd, $\zeta=\exp(2\pi i/M)$, $\xi=\zeta+\zeta^{-1}$ and $B=P+H\xi$.

## 1. Necessary floor identities

The norm of $B$ in the real cyclotomic field equals the homogeneous factor $A_n$ by [inverse pairing at conductor $M$](four/split.md). The sign of $H$ does not affect the norm since $4\mid M$. The order and residue-degree arguments there work at all odd primes. Thus at a failure all odd prime-ideal valuations of $B$ are even except possibly one over the largest odd prime $q\mid M$, with $e=M/q^{v_q(M)}\mid q\pm1$.

For $d>1$ the trace $\xi=\zeta^{-1}(1+\zeta^2)$ is a dyadic unit. Indeed $-\zeta^2$ has order $M/2$ for $b\ge3$ and $M/4$ for $b=2$. The only nonunit case for $d>1$ is $M=4p^a$ with odd prime $p$, where $|N(\xi)|=p$ by the norm of one minus a root of unity. At its prime over $p$ the root reduces to order four.

For odd $x$ and positive $u$ prime to $M$ use the real unit
$$
 E(x,u)=\zeta^{x(1-u)/2}(1-\zeta^{xu})/(1-\zeta^x).
$$
When $b=2$ require $u\equiv1\bmod8$. Compare $B$ with $\xi$ against $E$ by Hilbert reciprocity. At two the ratio is 1 modulo four, and at the possible odd prime of $\xi$ the unit reduces to one by the restriction on $u$. The real bit is $F_M(xu)-F_M(x)$, where
$$ F_M(x)=\sum_{M/4<j<M/2,\ (j,M)=1}\lfloor xj/M\rfloor\bmod2. $$
This follows from the sine quotient and positivity of $B$. If an extra odd prime over $q$ occurs with $e=4$, the same restriction on $u$ gives residue one. Otherwise $e>4$. Replacing $x$ by $q^{v_q(M)}x$ applies Frobenius to the reduction, preserving the symbol. At the new argument the floor difference vanishes by the interval cancellation of [the odd-index proof, §1](even/all-odd.md). Indeed neither $e/4$ nor $e/2$ is then a unit, full periods cancel by reflection, and deleting multiples of $q$ subtracts the same sum since $q\equiv\pm1\bmod e$. Under failure all remaining odd-prime contributions are trivial. Thus $F_M(xu)=F_M(x)$.

We may reduce $d$ to its radical by sampling with the removed odd factor, as in [the nonsquare argument](quadratic.md). If $b=2$ and $d$ is a power of 3 greater than 3, retain 9. The case $d=1$ is treated separately. The only conditions used below are

* at $b=2$, constancy on gcd classes among lifts $x\equiv1\bmod8$,
* at $b\ge3$, equality for odd $x,x'$ congruent modulo $d$.

These follow by choosing a unit multiplier by CRT. In the second case choose it to be 1 modulo $d$ and to carry $x$ to $x'$ modulo $2^{b+1}$. In the first case lifts agreeing modulo $8d$ certainly give the same floors modulo two.

## 2. Exactly one factor of two in the index

Here $M=4d$. At $n=6$ we have $A_6=P^2-3H^2\equiv5\bmod8$, excluding a square or three times a square. Otherwise for $x\equiv1\bmod8$ write $j=d+2i$ with $0<i<d/2$, $(i,d)=1$. Write $r_i=z_d(xi)$ for the centered remainder and $h_i=(xi-r_i)/d$. The summand modulo two equals
$$
 \left\lfloor\tfrac14+\frac{xi}{2d}\right\rfloor=\lfloor h_i/2\rfloor
 =\frac{h_i-[i\text{ odd}]-[r_i\text{ odd}]}2+[i\text{ odd}][r_i\text{ odd}].
$$
At fixed gcd the multiset $|r_i|$ is unchanged. The change between two such lifts is therefore
$$
 \Delta F_M\equiv-\sum_i\Delta r_i/(2d)+\sum_i i\Delta r_i
 \equiv\Delta B_d(1,x)\pmod2.
$$
Here $B_d$ is the weighted centered sum in §4 of the base paper, equal at $(1,x)$ to $\sum_i r_i/2-\sum_i ir_i/d$. The last congruence holds in rationals of odd denominator since $\sum_i\Delta r_i$ is even. Simultaneous doubling and symmetry give $B_d(1,x)=-B_d(2x,1)$ exactly. Thus $B_d(x,1)$ is constant modulo two on each gcd class. The same is true at $(x,2)$ by simultaneous scaling. The identity for $B_d(x,2)-2B_d(x,1)$ in [the odd proof, §2](even/all-odd.md) now gives its floor law (A) with zero right side at $d$. That contradiction includes the direct test at 9.

## 3. At least two factors of two in the index and $d>1$

Write $m=M$ after reduction, with $d$ squarefree. For $v\mid d$, take $N=Av$ with $A=2^b,2^{b-1},2^{b-2},2^{b-3}$ and weights $w_N=\mu(d/v)$ times $2,-5,4,-1$ respectively. Their sums satisfy
$$ \sum w_N=\sum w_N/N=0,\qquad W=\sum w_NN=3\cdot2^{b-3}\varphi(d). $$
Using the sawtooth and $D_N$ of the base paper, set
$$
 \Omega(c,e)=\sum_N w_N D_N(c,e)/N,\qquad
 C(x)=\sum_N w_N\gcd(x,N)^2/(12N).
$$
In particular $C(x)=0$ for odd $x$ and $C(0)=W/12$. Write $S_m(c,e)=\sum_i^* A(ci/m)A(ei/m)$ for the **unscaled** sum over units, now using $A$ for the sawtooth. For odd $c,e$,
$$ \Omega(c,e)=2S_m(c,e)-3S_m(c,2e)+S_m(c,4e). $$
Indeed summing along two or four lifts gives $S_m(c,2^i e)=S_{m/2^i}(c,e)$ for $i=1,2$, then inclusion-exclusion gives the indicated weights. Pair opposite representatives and use $2A(t)-3A(2t)+A(4t)=-[t>1/4]$ on $(0,1/2)$ away from $1/4$. This gives
$$
 \Omega(x,1)/2=-\sum_{\rm upper}A(xj/m)=F_m(x)+\#\mathrm{upper}/2-xR,\qquad
 R=\sum_{\rm upper}j/m=3\cdot2^{b-6}\varphi(d),
$$
using the actual integer floor sum for the equality and inclusion-exclusion for $R$.

Move each prime of $r=\gcd(e,d)$ by the exact $S$ identity of §4 of the base paper (divide its scaled identity by the level). For coprime odd $c,e$ this gives $\Omega(c,e)=\mu(r)\Omega(x,1)$ where $x=0\bmod r$ and $x=c/(e/r)\bmod m/r$. All three $S$ terms use the same adjusted first entry since the moved primes are odd. The representative for $e/r$ can be chosen freely at primes of $r$.

Take $h=\left(\begin{smallmatrix}1&0\\2d&1\end{smallmatrix}\right)$. On a Farey edge with columns $(a,c),(a',e)$ of determinant $\sigma=\pm1$ and odd denominators, $h$ changes $c,e$ to $c',e'$ by adding $2da,2da'$. Then $x'\equiv x\bmod d$ and
$$ x'-x\equiv r\cdot2d\sigma/(ee')\pmod{2^b}. $$
Since $2^b R$ is even, under failure the signed change $\sigma\Delta\Omega/2$ is congruent modulo two to $-2dR\mu(r)r/(ee')$. When $2dR$ is integral this bit is constant. Otherwise $b=3$ and $d=p\equiv3\bmod4$ is prime. Now $\mu(r)r\equiv1\bmod4$ and $ee'\equiv(-1)^{a'}\bmod4$. In both cases the changes cancel modulo two along every even-length path with odd denominators, since successive numerators alternate parity.

### Paths allowing both orientations

On a Farey path $u_i=(a_i,c_i)$ from $\infty=(1,0)$ to $\gamma\infty$, $\gamma\in\Gamma(m)$, adjoin virtual previous vertex $u=(0,1)$ and virtual next vertex $\gamma u$. Set $\sigma_i=\det(u_{i-1},u_i)=\pm1$ and define $b_i u_i=\sigma_i u_{i-1}+\sigma_{i+1}u_{i+1}$. Include both endpoints in the vertex sum in the cost
$$ \sum_{\rm actual\ edges}\sigma_i\Omega(c_{i-1},c_i)-\sum_{\rm actual\ vertices} b_i C(c_i). $$
Changing the sign of a representative has no effect. The cost depends only on the endpoints and virtual neighbors. Indeed
$$ \Omega(c,e)-\Omega(c,c+e)-\Omega(c+e,e)=-C(c)-C(e)-C(c+e). $$
In the cotangent transform of §4 of the base paper, at each nonzero index modulo $N$ the addition identity gives one before division by four. When $N\mid xi$ for one of $x=c,e,c+e$, the correction is minus the squared cosecant of the other nonintegral angle. For $g=\gcd(x,N)$ this sums to $-(g^2-1)/3$ since the other entry is coprime to $g$. The constant cancels by $\sum w_N=0$. Inserting $u+v$ on an edge $(u,v)$ changes both endpoint coefficients by $\det(u,v)$ and gives the same coefficient at the new vertex. Hence the cost is unchanged. Backtracks also cancel. These moves generate the path relations. In a loop with positive denominator representatives, delete a largest denominator greater than 1 by joining its two neighbors. They have smaller denominators and either coincide or are the two solutions with determinant $\pm1$ and positive smaller denominator. Edges between integers bound triangles with infinity.

For $\gamma=\left(\begin{smallmatrix}a&B\\L&D\end{smallmatrix}\right)$ with $L>0$ take a positive-denominator path after the start with consecutive determinants one and length $l$. By equation (10) of the base paper divided by $12N$ and summed with weights, the cost equals
$$ \sum_N w_N s(a,L/N)-W s(a,L)+(W/12)\left(3(l-1)-\sum_{i=0}^l b_i\right). $$
The unweighted identity works for even $N$ as well. We have
$$ \sum b_i-3(l-1)=(a+D)/L-12s(a,L). $$
Indeed $R_j=(a_j-c_{j-1})/c_j-12s(a_j,c_j)$ satisfies $R_1=b_0$, and Dedekind reciprocity gives $R_{j+1}-R_j=b_j-3$ since $a_j^{-1}\equiv-c_{j-1}\equiv c_{j+1}\bmod c_j$. Finally $b_l=(D+c_{l-1})/L$. Thus the cost is $-\sum w_N\Phi(\gamma_N)/12$ where $\gamma_N$ has upper-right entry multiplied by $N$ and lower-left divided by $N$, and $\Phi$ is the Rademacher function. At $L<0$ use $-\gamma$, and at $L=0$ the zero-edge path gives $-WB/12$ for translation by $B$.

Now connect $\infty$ to $u$, then $u$ to $\gamma u$ by an odd-denominator path, then $\gamma u$ to $\gamma\infty$. Every reduced fraction with odd denominator greater than one has a neighbor of smaller positive odd denominator by choosing a sign of the numerator inverse, and integers connect by adjacent integers. The middle path has even length by numerator parity. The outer edges contribute zero, both endpoint coefficients vanish by the virtual neighbors and the interior corrections vanish. Applying $h$ to just the middle path gives the corresponding construction for $h\gamma h^{-1}$ since $hu=u$. Thus the two costs agree modulo four under failure.

### A contradiction at the cusp

Use canonical logarithms and put $f(z)=\prod_N\eta(Nz)^{w_N}$. By the logarithmic eta transformation formula and $\sum w_N=0$, the change of $\log f$ under $\gamma$ equals $-\pi i$ times the cost. This also holds for translations. Hence $\exp((\log f(hz)-\log f(z))/2)$ is invariant on $\Gamma(m)$. It is holomorphic on the upper half-plane and meromorphic at cusps, as is clear on taking the 48th power and using discriminant products. Its Fourier expansion has bounded denominators over a number field by the integral-basis argument of [Appendix A](../fibonacci/unrestricted.md).

Remove the leading monomial and constant. For $N\mid2d$ the normalized factors cancel. In detail let $g=(N,2d)$ and use a determinant-one matrix with first column $(N/g,2d/g)$. Inverting its action on $Nhz$ gives $(g^2/N)z$ plus a rational shift. When $N\mid 2d$ the shift can be taken integral. The powers of $2dz+1$ cancel across all factors. Otherwise $g=2v$ and the transformed rate is $4v/A$, while the untransformed rate is $N$. All shifts give roots of unity as multipliers in the expansion. Remove even weights by normalized Euler products with integral inverses. Among remaining odd weights the least rate $4/2^{b-1}$ occurs uniquely at $A=2^{b-1},v=1$. For $b=3,4$ the $A=2^{b-3}$ terms cancel. For $b\ge5$ their least transformed rate is four times larger. The untransformed rates are larger in every case.

Thus we have a series with constant one and bounded denominators whose square is integral with first nonconstant coefficient an odd integer times a root of unity. At any prime over two the series itself must be integral, by minimally scaling away denominators and reducing its square in the residue field. But then its square's first nonconstant coefficient is divisible by two, a contradiction.

## 4. Pure powers of two

At $n=4$, $A_4/2=P^2/2-H^2\equiv7\bmod8$, so it has an odd prime of odd valuation, necessarily primitive by the order argument. At $M\ge16$ a power of two, $\pi=\xi$ has absolute norm 2 and is a uniformizer in the totally ramified dyadic field. Put $e=M/4=v_\pi(2)$ and $a=B/\pi$. Then $v_\pi(1-a)\ge2e-1$ since $H\equiv1\bmod4$.

For a pair of conjugates of $E=1+\xi$ their product $1+y$ satisfies $v_\pi(y)\ge2$ since the conjugates of $\pi$ agree modulo $\pi^2$. The dyadic symbol against $a$ is trivial. Indeed solve
$$ t+\frac{(1-a)y}{4}t^2=1 $$
by Hensel's lemma at the simple residue root 1, since the quadratic coefficient has valuation at least one. With $z=(y/2)t$, the norm of $1+z+z\sqrt a$ is $1+y$. This corrected argument only requires $z$ in the field. See the [counterexample to a stronger integrality assertion](review/even.md).

The unit $E=\zeta^{-1}(1-\zeta^3)/(1-\zeta)$ has an odd number of negative conjugates by counting odd $j$ in $(M/3,M/2)$ using $M\equiv4,8\bmod12$. Its conjugate signatures span all signatures because the Galois group is cyclic of order $e$ and their defining polynomial is prime to $X^e-1=(X+1)^e$ over $\mathbb F_2$. Pair products therefore span all even-weight signatures. Under failure, Hilbert reciprocity would make the upper-quarter indicator orthogonal to all of these, impossible since it is nonconstant.
