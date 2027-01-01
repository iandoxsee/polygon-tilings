# The zero slice at auxiliary level 15

Research draft for review. **Result (§6).** The two differences at 3 and 5 detect the quarter function at every odd level greater than one coprime to 15. All functions take values in the binary field unless otherwise stated. Use the centered function $F$ of [the argument at 5, §3](q5.md) at squarefree level $K=15m$ with $(m,30)=1$, $m>7$. Label its projective arguments in order by the coordinates $x$ at the primes of $m$, then the coordinate at 5, then the coordinate at 3. Use
$$
 f(x)=F(x,0,0),\quad h(x)=F(x,0,1),\quad
 g(x)=F(x,1,0),\quad c(x)=F(x,2,0),\quad
 A(x)=F(x,1,1),\quad B(x)=F(x,2,1).
$$
Call a function old if it is a sum of functions each independent of one of the prime coordinates of $m$. The products of all projective lines or all affine lines will be distinguished as needed.

## 1. Claim

**The zero slice $f$ cannot be old.** Even oldness of its affine restriction suffices for contradiction.

We use the formula of [Mixed digits, §2](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/mixed-digit.md) that $J(x)=F(x)+F(2x)$ cannot be old on the affine inputs of $K$. Here all coordinates, including those at 3 and 5, are doubled simultaneously. The nonvanishing of the full mixed additive difference in that draft is the analytic input.

We first justify the infinity sum rule for $F$ itself. At any prime $r\mid K$ the sum over its finite entries equals the entry at infinity. On affine inputs elsewhere, represent the finite entries by $a+kN$ with $N=K/r$ and $0\le k<r$. Before parity reduction let $I_v(a)$ be the raw half difference at $(a,1)$ from [the semiprime proof, §2](semiprime-proof.md). For $v\mid N$, summing over $k$ gives
$$
 \sum_k I_{rv}(a+kN)=I_{rv}(ra)+r^2 I_v(a)-r I_v(ra).
$$
Indeed in $I_{rv}(a)=-\sum_{0<i<rv/2}i\, A_0(ai/(rv))$ distribution applies for $r\nmid i$. For $i=rj$ we get $r$ identical terms with argument $aj/v$, whereas the term in $I_{rv}(ra)$ has argument $raj/v$. Subtract the $r$ copies of $I_v(a)$ and compare with $I_{rv}(ra)-I_v(ra)$. The discrepancy is $(r-1)(r I_v(a)-I_v(ra))$, even at two by the fixed-gcd parity of the two half differences. This proves the sum rule by the factor move at $r$, and the other infinite slots may be moved to zero first with unit scalings. Consequently affine oldness implies projective oldness by linear extension, because a constant summed over an odd number of entries is unchanged.

## 2. Relations modulo old functions

Assume $f$ old. All substitutions below act separately on the projective lines by invertible matrices. We work modulo old functions on $m$. Denote equality in that quotient by $\sim$. The identities used are global negation, swap $F(x)=F(2/x)$, the infinity sum, the factor move, and the four-term rule
$$
 J(x,1+z,1+w)=F(x-1,z,w)+F(1-1/x,z/(1+z),w/(1+w)).
$$

* The sum over 3 at the zero slot of 5 gives $h(x)+h(-x)=f(x)+f(3x)\sim0$.
* The four-term rule at $z=w=-1$ and swap give $A(x)\sim0$.
* At $z=-1,w=0$, global negation gives $g(x)\sim h(1-x)+h(2x-2)$. At $z=0,w=-1$, one has $g(x)+c(2x)\sim h(1-x)$. Hence $c(x)\sim h(x-2)$.
* The sum over 5 at the zero slot of 3 gives $g(x)+g(-x)\sim c(x)+c(-x)$.
* The sum over 3 at slot 2 of 5 gives $B(x)\sim c(x)+g(3x)$, since the other finite nonzero slot is $A(2/x)$. The four-term rule at $z=w=1$ gives $B(-1/x)\sim B(1/x-1)$, hence $B(x)\sim B(-1-x)$.

## 3. Two incompatible frequency recurrences

Let $X$ be an arbitrary primitive $m$th root in the algebraic closure of the binary field, and write $H(X)=\sum_{x\bmod m}h(x)X^x$, analogously $G,B^\sharp$ for $g,B$. Old functions have zero coefficient there. Conversely if all primitive frequencies vanish the affine function is old by Fourier inversion, since all other frequencies miss some prime coordinate. This descends to the binary field, for example by expanding the commuting projections onto constants in each coordinate, given by summing over the odd finite line. Put $d_i=X^i+X^{-i}$ and $a_i=1+d_i$, with fractions in exponents interpreted modulo $m$.

The $g$ formula gives $G(X)=X(H(X)+H(X^{1/2}))$, and the sum with its inverse equals $d_2 H(X)$ by the $c$ formula and evenness of $h$. Since $d_1\ne0$, we have
$$
 H(X)=a_2 H(X^2),\qquad G(X)=(1+X^2)H(X).
$$
Next $B^\sharp(X)=X^2H(X)+(1+X^{2/3})H(X^{1/3})$ and $B^\sharp(X)=X^{-1}B^\sharp(X^{-1})$. Evaluate the latter at $X^3$ to obtain
$$
 (X^6+X^{-9})H(X^3)+(1+X^2)(1+X^{-5})H(X)=0.
$$
Cancel the common factor to obtain $d_1 H(X)=a_5 H(X^3)$ since $X^5\ne1$. Comparing the two orders of scaling by 2 and 3 gives
$$
 (a_2a_{10}+a_5 a_6 d_1)H(X^6)=0.
$$
The parenthesis is $1+d_1+d_4+d_5+d_6+d_7+d_8$. Multiplying it by $X^8$ gives the reduction of $\Phi_3\Phi_7\Phi_{15}$ in characteristic two. None can vanish at a primitive $m$th root by $(m,30)=1$ and $m>7$. Thus $H$ vanishes at every primitive frequency. By the infinity sum rule $h$ is projectively old, hence so are $g,c,A,B$ by §2.

These six functions determine all remaining slices by negation, swap and factor moves. Therefore $J$ is old, a contradiction. This proves the claim.

## 4. Support functions force a second contradiction

Suppose $f$ depends only on $S(x)$, the set of slots at zero or infinity. By §3 it is not old. Expanding its Boolean function as a multilinear polynomial in the individual support bits, the full product must therefore have coefficient one. Modulo old functions
$$
 f(x)\sim\prod_{p\mid m}[x_p\in\{0,\infty\}].
$$
All unit scalings preserve $f$. Repeating the substitutions of §2 with the support terms retained gives the following exact identities:
$$
\begin{aligned}
 h(x)&=h(-x),\qquad A(x)=f((x-1)/x),\\
 g(x)&=h(x-1)+h(2x-2)+A(x),\qquad c(2x)=h(2x-2),\\
 g(x)+g(-x)&=c(x)+c(-x),\\
 B(x)&=c(x)+g(3x)+A(2/x),\\
 B(x)+B(-1-x)&=A(-2x)+A(-(1+x)/x).
\end{aligned}
$$
In detail, the omitted terms in the two equations giving $g$ and $g+c(2x)$ in §2 are $f(5x/(x-1))$ and $f(3(x-1)/x)$ respectively, equal by support. To obtain the final identity apply the four-term rule at $z=w=1$, giving $A(2/y)+B(-1/y)=A(y-1)+B(1/y-1)$, and put $x=-1/y$.

Factor $X=\prod_{p\mid m}X_p$ by the CRT idempotents so that each $X_p$ has order $p$. Put
$$
 b_i=\frac{\prod_{p\mid m}(1+X_p^i)}{1+X^i}.
$$
These quantities are unchanged under simultaneous inversion. The Fourier coefficient of $A$ at $X$ is $(1+X)b_1$, since each slot must be 0 or 1. The coefficient of $A(2/x)$ is $X^2$, since only 2 is possible in each affine slot. For the two terms on the right of the last identity the allowed pairs are $\{-1/2,0\}$ and $\{-1,-1/2\}$, respectively, so their sum gives $(1+X^{-1})b_{1/2}$.

Consequently
$$
 G(X)=X(H(X)+H(X^{1/2}))+(1+X)b_1,
 \qquad G(X)+G(X^{-1})=d_2 H(X).
$$
This yields
$$
 H(X)=a_2 H(X^2)+b_2,\qquad G(X)=(1+X^2)H(X)+b_1.             \tag{1}
$$
Likewise
$$
 B^\sharp(X)=X^2(H(X)+1)+(1+X^{2/3})H(X^{1/3})+b_{1/3},
 \quad B^\sharp(X)+X^{-1}B^\sharp(X^{-1})=(1+X^{-1})b_{1/2}.
$$
Substitute $X^3$ and divide out $X^{-3/2}d_{5/2}d_1$. Thus
$$
 H(X)=V H(X^3)+D,\quad
 V=\frac{a_5}{d_1},\quad
 D=V+\frac{d_{3/2}}{d_1d_{5/2}}(b_1+b_{3/2}).                 \tag{2}
$$

Compute $H(X)$ by (1) followed by (2), and in the opposite order, using Frobenius for the doubled arguments. We obtain
$$
 R H(X^6)=N,\qquad
 R=a_2 V^2+Va_6,\qquad N=a_2D^2+b_2+V b_6+D.
$$
As $d_2 R$ is the nonzero parenthesis in §3, $P=N/R$ is well-defined at every primitive root. Equation (1) at $X^6$ now implies
$$
                    P+a_{12}P^2+b_{12}=0.                       \tag{3}
$$

## 5. A uniform bound by varying just one coordinate

Fix any prime $p\mid m$ and keep all $X_q$ with $q\ne p$ fixed. Write $Y=\prod_{q\ne p}X_q$ and parametrize by $X=t^2$, $X_p=t^2/Y$. Half powers use the unique square roots in characteristic two. For each of the $p-1$ primitive choices of $X_p$, the rational functions in (3) are defined. In the rational function field of $t$,
$$
 b_i=\Big(\prod_{q\ne p}(1+X_q^i)\Big)\frac{1+t^{2i}/Y^i}{1+t^{2i}}.
$$
Each $b_i$ with positive index here is regular at zero. In units of $X=t^2$, $V$ has a pole of order 4, while $d_{3/2}/(d_1d_{5/2})$ vanishes to order 2. Thus $D$ has pole order 4, $N$ has pole order 10 from its first term alone, and $R$ has pole order 6 by §3. Consequently $P$ has pole order 4. In (3) the middle term has pole order 20 and the other two terms have smaller orders. This is a nonzero rational function.

For an explicit degree bound take the height to be the larger degree of numerator and denominator in $t$. It is subadditive for sums, products and quotients of rational functions (nonzero divisors). Bounds are $4i$ for $a_i,d_i$, and $2i$ for $b_i$. Hence the following upper bounds suffice.

| Function | $V$ | $D$ | $R$ | $N$ | $P$ | Left side of (3) |
|---|---|---|---|---|---|---|
| Height | 24 | 49 | 104 | 195 | 299 | 969 |

Thus $p-1\le969$ by the root bound, uniformly in all other primes. A support function is impossible as soon as one prime exceeds 970.

## 6. Binary conclusion at odd levels

**Theorem.** For every odd $m>1$ prime to 15,
$$
                   \delta_3\delta_5 T_m(x,u)=1
$$
for some $x$ and some positive odd unit $u$. No upper bound on the prime factors or exponents is imposed.

Reduce first to squarefree $m$ by folding as in [the two-difference note, §5](q3.md). Suppose there is a miss. For affine $x=15b\bmod m$, the defining comparison gives
$$
 f(ux)+f(x)=T_{15m}(30b,u)=\delta_3\delta_5 T_m(2b,u).
$$
Indeed allow multiples of 3 and 5, then remove them by inclusion-exclusion. In each resulting interval the multiplier is odd, full periods cancel, and the remaining quarter folds by reflection. Every unit of $m$ lifts to an odd unit at $15m$. Hence $f$ depends only on affine gcd classes, and the factor move extends this to $S(x)$ on projective inputs. Sections 1–5 rule this out if any prime exceeds 970.

For the remaining levels the [prime-deletion certificate](smooth.md) is more than sufficient. Vanishing here implies vanishing after the extra difference by 2. The descending passes at bound 1000, excluding 3 and 5, leave 20, 3, 2 and then zero primes from an initial 165. The [checker](check_q15_odd.py) repeats the deletion and evaluates the affine identities with exact centered sums.

The theorem is a sign result. Applying it to a Lucas index requires a separate arithmetic transfer for the stronger test without the difference by two.
