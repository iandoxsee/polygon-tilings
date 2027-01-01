# Independent reflection at a product of two odd primes

A proof for review, following the notation of the [Lucas frontier notes at a526915](https://github.com/iandoxsee/polygon-tilings/tree/a526915/working-notes/lucas-frontier/sieve). The new step is a pair of distribution identities in §§4–6. The appendix supplies the nonvanishing input from the project's *Mixed digits* and *Block reflection* arguments, with a direct signed-cone verification of the path formula. This is a paper proof, without Lean verification.

## 1. Statement

Let $K=pr$ for distinct odd primes. Write $s=(-1,1)$ in CRT coordinates. For a positive odd unit $u$ modulo $K$, put
$$
 T_K(x,u)=\sum_{K/4<j<K/2,\ (j,K)=1}
 (\lfloor jxu/K\rfloor-\lfloor jx/K\rfloor)\pmod 2 .
$$

**Theorem.** There are $x,u$ with $T_K(sx,u)+T_K(x,u)=1$ if and only if $K\ne15$. One can take $x$ a unit.

Indeed $T_K$ is periodic in $x$ modulo $K$ and even in $x$, by the oddness of $u$ and the matching integral endpoints. Thus the choice of which prime to reflect is immaterial, and nonunits cannot detect the reflection. Take $p>r$.

We will check the proposed one-prime reduction, then retain more information than that reduction does. In particular the theorem does not require a universal assertion about the reduced word for arbitrary partner residues.

## 2. Centered sums and the floor comparison

Write $A(t)=\{t\}-1/2$ off the integers and zero on them, $B(t)=A(t+1/2)=A(2t)-A(t)$, and $P(t)=\{t\}^2-\{t\}+1/6$. Use the linear functional
$$
 \langle g\rangle=\sum_{v\mid K}\mu(K/v)v\sum_{i\bmod v}g(i/v).
$$
For a primitive pair $(c,e)$, meaning $\gcd(c,e,K)=1$, define
$$
 j(c,e)=-\tfrac12\langle A(ct)B(et)\rangle\pmod2.
$$
Reduction is in $\mathbb Z_{(2)}$. Scaling both arguments by a unit permutes summands. Inverting the substitution $t\mapsto 2t$ gives $j(e,c)=j(2c,e)$ by the formula for $B$. Negating a single argument preserves the bit.

Here are integrality details. For $(a,1)$ the individual contribution before the Möbius sign is
$$
 I_v(a)=-\sum_{0<i<v/2} i A(ai/v).
$$
The reduction of $2I_v(a)$ modulo two is the parity of the sum of $i$ with $v\nmid ai$. The full sum of $i$ is $(v^2-1)/8$, and the omitted sum has parity $(\gcd(a,v)^2-1)/8$ since $v$ is odd. The Möbius sums of these two expressions are even, by $64\mid(p^2-1)(r^2-1)$ and cancellation if a prime is missing from $a$. The swap handles a unit first entry. If neither entry is a unit, the only possible nonzero term is at $v=K$, where the two factors depend on disjoint CRT coordinates and have zero sum. This proves integrality in all cases.

In $I_v(ua)-I_v(a)$ the linear part vanishes modulo two, the endpoint corrections cancel and only odd $i$ contribute. Writing $i=v-2j$ replaces the floor difference by the one at $2aj/v$ modulo two. Inclusion-exclusion therefore gives
$$
 j(ua,1)+j(a,1)=T_K(2a,u).                                      \tag{1}
$$

We will use the elementary identity
$$
 A(U)A(V)=A(U-V)(A(V)-A(U))
 +\tfrac12(P(U)+P(V)+P(U-V)),                                \tag{2}
$$
valid unless both arguments are integers. It follows by ordering their fractional parts, including equality and zero separately. Bernoulli corrections here disappear after applying $-\langle\cdot\rangle/2$ and reducing. Indeed
$$
 \langle P(at)\rangle=[K\mid a](p^2-1)(r^2-1)/6,
 \qquad \langle P(at+1/2)\rangle=-\tfrac12\langle P(at)\rangle
$$
by distribution at odd denominators. Even after dividing by four these are even at 2. Applying (2) to $ct+1/2,et+1/2$ and expanding the first $B$ on the left gives
$$
 j(c,e)+j(e,c)=j(c-e,e)+j(c-e,c).                             \tag{3}
$$

## 3. What vanishing forces

Let $F(x,z)$ denote $j(c,e)$ in the projective coordinates $c/e$ at $p,r$. In particular $F(x,z)=F(2/x,2/z)$. Suppose the claimed difference vanishes for all inputs. By (1) and transitivity on units, for nonzero finite $x$,
$$
 F(-x,z)+F(x,z)=\epsilon E(z),\qquad
 E(z)=[z\ne0,\infty].
$$
On the two axes this follows from global negation. For now allow either bit $\epsilon$.

Put $J(x,z)=F(x,z)+F(2x,2z)$ and $\tau z=z/(1+z)$. Then $J$ is even in $x$, and (3) reads
$$
 J(x,1+z)=F(x-1,z)+F(1-1/x,\tau z).
$$
For $V_x(z)=F(x-1,z)+F(x+1,z)$, comparison at $x,-x$ gives
$$
 V_x(z)+\epsilon E(z)=V_{1/x}(\tau z)+\epsilon E(\tau z)
$$
when $x\ne0,\pm1,\infty$. Applying this twice gives invariance under $\tau^2$, hence under $\tau$ of order $r$. At $x=0$ the corrected expression is identically zero. At $x=1$ one finds $V_1(\tau z)=V_1(z)+\epsilon E(z)$.

Write $[a]_p$ for the least nonnegative residue, $L(a)=[a/2]_p\bmod2$, $I(a)=L(2/a)=[1/a]_p\bmod2$. For finite nonzero $a,b$ put $D(z)=F(a,z)+F(b,z)$. Traverse $2,4,\ldots,2(p-1)$ modulo $p$. The midpoints of consecutive entries avoid $\pm1$, and $L$ alternates. Thus
$$
 D(z)+\epsilon(L(a)+L(b))E(z)
$$
is invariant under $\tau$. The swap gives the same assertion with $I$ for the conjugate upper shear. The lower shear is transitive off zero, the upper off infinity. Hence, for any finite unit $w$,
$$
 \begin{aligned}
 D(w)+D(\infty)&=\epsilon(L(a)+L(b)),\\
 D(w)+D(0)&=\epsilon(I(a)+I(b)).
 \end{aligned}                                                \tag{4}
$$
In particular $D$ is constant on the finite units.

**Why $\epsilon=1$.** If it were zero, all $V_x$ for finite $x$ would be lower-shear invariant, including $V_{-1}=V_1$. Thus $F(a,z)+F(b,z)$ is lower-shear invariant for all finite $a,b$. For both nonzero it is constant by (4). For $a=0,b=1$ it can differ from a constant only at $z=0$. Consequently $J(a,z)+J(1,z)$ is constant for every finite $a$, since simultaneous doubling preserves zero. The case $a=\infty$ follows from $J(a,z)=J(1/a,1/z)$. So $J$ is a sum of functions of individual coordinates.

Modulo such sums, (3) and $J=0$ in the quotient make $j$ invariant under both swapping and $(c,e)\mapsto(c,e+c)$, by setting $c-e$ to the new first coordinate in (3). Powers of the two shears isolate either prime by CRT. In the quotient this forces $F$ itself to be a sum of single-coordinate functions. Indeed for two fixed second coordinates the difference of the corresponding columns changes by a constant under either first-coordinate shear. Its odd order forces that constant to be zero, and transitivity makes the column difference constant. This contradicts the nonvanishing lemma in the appendix.

### Audit of the one-prime reduction

Write $H(a)=F(a,0)$, and put $h_p(a)=\sum_{p/4<i<p/2}\lfloor 2ai/p\rfloor\bmod2$. For $a\ne0$, summing over the $r$ lifts in the definition of $j$ gives
$$
 H(a)=r I_p(a/r)-I_p(a),\qquad F(a,\infty)=r I_p(ra)-I_p(a)\pmod2.
$$
For the first formula use $(rk,1)$ with $k=a/r$ modulo $p$. For the second take $c\equiv ra\pmod p$, $c\equiv1\pmod r$, $e=r$. Distribution of $A$ or $B$ over the lifts gives the stated factors. Differences of $I_p$ on nonzero arguments are integral at two and agree modulo two with differences of $h_p$, by the individual floor calculation in (1). This is important since $I_p$ itself can have a half-integral part. It follows that $F(a,\infty)=H(ra)$ modulo two, since the difference is $(r+1)(I_p(ra)-I_p(a))$.

Adding the two lines of (4) now proves that
$$
 h_p(ra)+h_p(a/r)+L(a)+I(a)
$$
must be constant. This verifies the proposed implication. The rest of the proof uses the two lines of (4) separately.

## 4. Distribution at 3 and 5

Let $q=3$ or $5$ with $q\nmid K$. Define, for $d=c-e$,
$$
 R_q(c,e)=j(2qe,d)+j(qe,d)+j(qc,d),\qquad
 S_q(c,e)=R_q(c,e)+j(d,qe)+j(d,qc).
$$
The following relation holds on every primitive pair, with $c/2$ interpreted modulo $K$:
$$
 0=j(qc,e)+j(c,qe)+\sum_{\sigma=\pm1}
 \left(R_q(c,\sigma e)+[q=5] S_q(c/2,\sigma e)\right).       \tag{5}
$$
Each output pair is primitive because its defining matrix is invertible at $p,r$.

**Proof.** Sum $A(ct+i/q)B(et+k/q)$ on every line through zero of the $(i,k)$ plane over $\mathbb F_q$, then add the line sums. This counts the full grid plus $q$ extra origins. By distribution the grid gives $A(qct)B(qet)$, and after applying $-\langle\cdot\rangle/2$ the total is $(1+q)j(c,e)=0$ modulo two. The two axes give the first two terms in (5).

The lines $i=\pm k$ reduce by oddness, up to an overall sign, to the sum of $A(U)B(V)$ with $U=ct+k/q$, $V=\sigma et+k/q$. In (2) use $U,V+1/2$. The difference term is $B((c-\sigma e)t)$, multiplied after summation by $B(q\sigma et)-A(qct)$. Expanding $B(q\sigma et)$ as a difference of two $A$'s gives exactly $R_q(c,\sigma e)$ modulo two.

For $q=5$ the remaining lines have $i=\pm2k$. Choose an integer $w$ representing $c/2$ and put $U=wt+k/q$, $V=\sigma et+k/q$. Use $A(2U)=A(U)+B(U)$. The first part gives $R_q(w,\sigma e)$. For the second apply (2) to $U+1/2,V+1/2$. This yields $A((w-\sigma e)t)(B(q\sigma et)-B(qwt))$ after summation, giving the other two terms in $S_q$.

Every application has at least one half-shifted argument with underlying odd denominator, excluding the joint integer exception. The Bernoulli terms with varying $k$ sum to $q^{-1}P(qY)$ by distribution, and fixed terms give $qP(Y)$. The estimates after (2) apply unchanged since $q$ is odd. Reduction is made after summing each line, so no integrality of the individual shifted products is needed. This proves (5).

## 5. Neither prime is 3

Use $q=3$ and $e=1$. Evaluate (5) at the four CRT values $c=(x,z)$ with
$$
 x\in\{4,-2\},\qquad z\in\{1,2\}.
$$
Here $p\ge7$, $r\ge5$. Add the four equations. The first-coordinate arguments of every output are nonzero and finite. All second-coordinate arguments stay nonzero and finite except in $R_3(c,1)$ at $z=1$, where they are infinite. Hence by (4) only that triple contributes, and the two values at $x=4,-2$ of
$$
 L(2b)+L(b)+L(b+3),\qquad b=3/(x-1)
$$
must agree. But $b=1,-1$, respectively. Since $L(-a)=1+L(a)$ for nonzero $a$, $L(4)=0$ and $L(2)=1$, the two values differ by one. This is a contradiction.

## 6. The level $3p$

Suppose first $p\ge17$. Take $q=5$, $e=1$, $z=1,0$ and $x=3,4$. Again add the four equations (5). All first-coordinate arguments are nonzero and finite. For a given output first coordinate $a$, the following table records the function to be added at each $x$ by (4). An entry means the sum of that function at the two values of $x$. Write $*$ for a finite unit in the second coordinate.

| Second coordinates at $z=1,0$ in either order | Function |
|---|---|
| $*,*$ | $0$ |
| $*,0$ | $I(a)$ |
| $*,\infty$ | $L(a)$ |
| $0,\infty$ | $I(a)+L(a)$ |

Both axis terms give $I$. For clarity the individual contributions in the four groups are below, in the order defining $R,S$. Put $y=x/2$. A minus sign on a full argument may be dropped, since it adds a constant bit which cancels between the two $x$ values.

| Group | First arguments up to sign | Functions in order |
|---|---|---|
| $R_5(c,1)$ | $(10,5,5x)/(x-1)$ | $L,L,L+I$ |
| $R_5(c,-1)$ | $(10,5,5x)/(x+1)$ | $0,0,I$ |
| $S_5(c/2,-1)$ | $(10,5,5y)/(y+1), (y+1)/5,(y+1)/(5y)$ | $L,L,L+I,I,I+L$ |
| $S_5(c/2,1)$ | $(10,5,5y)/(y-1), (y-1)/5,(y-1)/(5y)$ | $0,0,I,0,L$ |

For example $z/2=-1$ at $z=1$ in $\mathbb F_3$, so the denominator $y+1$ vanishes in the second coordinate there. At $z=0$ the third argument of that group has second coordinate zero, and its last has second coordinate infinity.

Write $[u]_p$ for reduction of a rational number using field division. Replacing $L(a),I(a)$ by the parities of $[a/2]_p,[1/a]_p$ and canceling duplicate terms, (5) says that the sum of $[u]_p$ over the following list is even:
$$
 \frac53,\ \frac52,\ \frac{15}4,\ \frac2{15},\ \frac4{15},\ 1,\ \frac32,\
 \frac13,\ 3,\ \frac16,\ \frac1{30},\ \frac14,\ \frac3{10},\ \frac1{10}.       \tag{6}
$$
In fact it is odd. For every reduced fraction $a/b$ in the list, $0<a<p$ and $2b\mid120$. Choose $0\le k<b$ with $kp\equiv-a\pmod b$. Then $[a/b]_p=(a+kp)/b$, whose parity depends only on $p$ modulo $2b$. Here is the complete finite calculation. Each column gives the result at **both** $d$ and $d+60$ modulo 120. Before canceling between the two $x$ values, the lists for $x=3,4$ respectively are
$$
 (5/3,5/2,5/4,15/4,2/15,4/15,1,3/2,1/3,3,1/6,1/30),
 \quad (5/4,1/4,3/10,1/10).
$$

| $d$ | 1 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 | 49 | 53 | 59 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $x=3$ |0|0|0|0|0|0|0|0|0|0|0|0|0|0|0|0|
| $x=4$ |1|1|1|1|1|1|1|1|1|1|1|1|1|1|1|1|

One may reproduce the total row directly from (6) by substituting $120+d$ and $180+d$ for $p$ in each column. These representatives need only be coprime to 120. The accompanying [checker](check_semiprime.py) derives the lists directly from the homogeneous pairs in (5) and checks all 32 classes. This contradiction settles $3p$ for $p\ge17$.

For the remaining levels $21,33,39$ there are short direct checks given below. At $K=15$ the only positions are $4,7$ and $s=4$ up to global sign. The sum
$$
 f(t)=\lfloor8t/15\rfloor+\lfloor14t/15\rfloor\pmod2
$$
satisfies $f(4t)+f(t)=1$ at $t=1,2,4,7$, hence on all units by negation. It is zero after differencing on the nonunits since $4t=\pm t$ there and $f$ is even. Thus (1), or the original floors at $x=2t$, gives identically zero reflection difference.

| $K$ | $s$ | Positions | $x$ | $u$ | $T_K(x,u)$ | $T_K(sx,u)$ |
|---|---|---|---|---|---|---|
|21|13|8, 10|1|5|1|0|
|33|10|10, 13, 14, 16|1|5|0|1|
|39|25|10, 11, 14, 16, 17, 19|1|11|1|0|

This proves the theorem, subject to the lemma proved next.

## Appendix. Why the centered sum cannot split

**Lemma.** $F(x,z)$ on the two projective lines is not of the form $U(x)+V(z)$.

This is the part of the argument from [Mixed digits, §§3–4](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/mixed-digit.md). We include details to specify the analytic inputs. We use the classical logarithmic transformation law of Dedekind's eta function and the bounded-denominator theorem for holomorphic modular forms of integral weight on principal congruence subgroups with number-field coefficients (equivalently the integral Fourier basis for cusp forms, Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Theorem 3.52).

### A. The signed path formula

Put
$$
 w_v=v\mu(K/v)-[v=1]\varphi(K),\quad
 f(z)=\prod_{v\mid K}\eta(vz)^{w_v},\qquad
 C(t)=\sum_{v\mid K}\frac{w_v\gcd(t,v)^2}{12v}
 =\frac{[K\mid t](p^2-1)(r^2-1)-\varphi(K)}{12}.
$$
Then $\sum w_v=0$. Write $W=\sum vw_v$, $\Omega(c,e)=\langle A(ct)A(et)\rangle$. Thus $(\Omega(c,e)-\Omega(c,2e))/2$ reduces to $j(c,e)$.

For $\gamma=\left(\begin{smallmatrix}a&b\\m&d\end{smallmatrix}\right)\in\Gamma(K)$ choose a Farey path of primitive columns from $u_0=(1,0)$ to $u_h=\gamma u_0$, with virtual neighbors $u_{-1}=(0,1)$ and $u_{h+1}=\gamma u_{-1}$. Write $u_i=(a_i,c_i)$, $\sigma_i=\det(u_{i-1},u_i)=\pm1$ and $b_i u_i=\sigma_i u_{i-1}+\sigma_{i+1}u_{i+1}$. Paths exist by the Euclidean algorithm. With canonical logarithms the change of $\log f$ is $-\pi i$ times
$$
 \mathcal C=\sum_{i=1}^h\sigma_i\Omega(c_{i-1},c_i)
               -\sum_{i=0}^h b_i C(c_i).                       \tag{7}
$$
In particular $\mathcal C\in\frac1{12}\mathbb Z$.

Here is a verification by signed cones, adapting [the project's equation (10)](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/fibonacci/unrestricted.md). Choose signs of all columns to make $\ell(A,B)=A+tB$ positive at the actual vertices, with $t$ generic. These sign changes do not alter (7). For $m\ne0$ choose the final representative with $m>0$ and take $t$ sufficiently large, changing the sign of $\gamma$ if necessary. In each oriented cone sum $\exp(-z\ell)$ over the lattices $\mathbb Z^2+(x/v,0)$ for $x\bmod v$, with weight $w_v$ for each shift, then over $v\mid K$. Use the increasing angular interval including its first ray but excluding its last, with a minus sign for reversed orientation. The signed sums telescope on the open half-plane $\ell>0$.

For a positive cone spanned by $u,w$, each point $su+tw$ in the half-open parallelogram $0<s\le1,0\le t<1$ contributes the Laurent constant
$$
 (s-1/2)(t-1/2)+
 \frac{\ell(u)}{2\ell(w)}P(s)+\frac{\ell(w)}{2\ell(u)}P(t)
$$
by two geometric series (here $t$ in the parallelogram is a local variable). On a unimodular edge the coordinates modulo one are $c_w x/v,-c_u x/v$. A single integral coordinate cancels against the opposite point, and the joint integral correction $-1/4$ at $x=0$ cancels by $\sum w_v=0$. Thus the product part is $-\Omega(c_u,c_w)$. Bernoulli distribution gives
$C(c_w)\ell(u)/\ell(w)+C(c_u)\ell(w)/\ell(u)$. Reversing the edge negates the total. Collecting interior vertices and accounting for the virtual neighbors gives for the whole path
$$
 -\mathcal C+\frac W{12}\left(t-\frac{b+td}{a+tm}\right).
$$
On the cone directly between the endpoints take $t'=j/m$ and $s\equiv x/v-aj/m$ modulo one, $0\le j<m$. The product part is $-\sum w_v s(a,m/v)$, where $s(a,n)=\sum_{j\bmod n}A(j/n)A(aj/n)$. Indeed summing over $x$ uses distribution, then grouping $j$ modulo $m/v$ uses it again. Joint integral corrections again cancel. Each Bernoulli sum for fixed $v$ equals $v/(6m)$ since $v\mid m$ and $(a,m)=1$. Thus the Bernoulli part is $W(a+tm+1/(a+tm))/(12m)$. Equating gives
$$
 \mathcal C=\sum w_v s(a,m/v)-W(a+d)/(12m).
$$
This is precisely the cost in the logarithmic eta formula applied to the matrices with entries $a,vb,m/v,d$ (the common logarithm and constant cancel). For $m=0$ the signed cone sum is zero and the endpoint formula gives $-Wb/(12d)$, as required for translations. Integrality after multiplication by 12 follows from the integral Rademacher function in the eta transformation formula.

### B. Take a mixed difference of logarithms

Set $H(z)=f(z)/f(z/2)$. For $\gamma\in\Gamma(2K)$ take the path first to $u=(0,1)$, then along a nonempty path to $\gamma u$, then to $\gamma(1,0)$. A backtrack is allowed. Between each pair of adjacent odd numerators insert the sum of their columns. Numerator parities now alternate since two even numerators cannot be adjacent. Halving the fractions in lowest terms halves an even numerator and doubles the denominator at an odd numerator. Determinants are preserved. The resulting path including the virtual neighbors serves $\gamma'=\left(\begin{smallmatrix}a&b/2\\2m&d\end{smallmatrix}\right)\in\Gamma(K)$. The difference of costs computes the change of $\log H$ divided by $-\pi i$.

For $n=0,4p,4r,4p+4r$ take $h_n=\left(\begin{smallmatrix}1&0\\n&1\end{smallmatrix}\right)$ and signs $e_n=+1,-1,-1,+1$, respectively. Repeat the construction for $h_n\gamma h_n^{-1}$ by shearing just the middle path by $h_n$, since $h_nu=u$. The halved middle path is sheared by $h_{2n}$. Let $M_n$ be the resulting difference of costs. If $F$ split, then
$$
 \sum e_n M_n\in4\mathbb Z_{(2)}.
$$
Indeed the outer edges have zero $\Omega$ from the endpoint denominator divisible by $K$. Each middle edge contributes twice the signed quantity defining $j$, with the doubled denominator placed second. Toggling $4p$ or $4r$ changes just one of the two projective coordinates of that denominator pair, so the mixed sum of its bits vanishes under splitting. Each pair stays primitive by unimodularity. In $C(c_i)$ the indicator term already vanishes modulo four at 2. For the constant term all interior middle coefficients are unchanged under shearing, the endpoint coefficients vanish, and the two junction coefficients are affine in $n$. At $u$ this follows by replacing its neighbor $(a',d')$ by $(a',d'+na')$, and at the other junction by pulling back by the inverse conjugated matrix. The same reasoning applies after halving. Mixed sums kill these affine functions.

By (7), $3\sum e_n M_n\in4\mathbb Z$. Hence
$$
 G(z)=\exp\left(\tfrac32\sum_n e_n\log H(h_n z)\right)
$$
is invariant under $\Gamma(2K)$. It is holomorphic in the upper half-plane and meromorphic at the cusps, as is seen on raising it to the sixteenth power using $\eta^{24}=\Delta$ and cancellation of the weights.

### C. A single odd coefficient

Use $X=\exp(2\pi iz/(2K))$. For $g=\gcd(v,n)$ the rates of the two eta arguments $vh_n z$ and $v(h_n z)/2$ after transformation are $g^2/v$ and $g^2/(2v)$ with rational shifts. Indeed clear denominators, divide the first columns $(v,n)$ and $(v,2n)$ by $g$, and complete to unimodular matrices. Removing these on the left leaves triangular maps with the indicated rates. Variable weight factors cancel. After stripping the leading scalar and monomial from $G$, its series has constant one and its square has algebraic integer coefficients by the Euler products. The rate $1/(2K)$ occurs only for the second argument at $v=K$, $n=4p+4r$. Thus the linear coefficient of the square is $\pm3K$ times a root of unity.

The leading exponent of $G$ in $X$ is integral by translation invariance, and the normalized coefficients belong to one number field by taking the formal square root. They have bounded denominators by the congruence modular form theorem stated above. Explicitly multiply the scalar-normalized $G$ by a large power of $\Delta$ to get a cusp form, express it in an integral Fourier basis using a nonsingular finite minor, then divide by the power of $\Delta$ using its integral inverse Euler product.

At a prime above two the normalized series is therefore integral. Otherwise scale by the smallest positive power of a uniformizer making it integral. Its reduction would be nonzero with square zero in a power series ring over a field. But the linear coefficient of an integral square with constant term one is divisible by two, contradicting the unit $\pm3K$ times a root of unity. This proves the lemma.
