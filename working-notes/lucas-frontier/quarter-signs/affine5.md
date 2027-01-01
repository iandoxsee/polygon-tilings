# The common test when 5 is the only missing prime

**Theorem, proof draft for independent review.** Let $m>1$ be odd and prime to 5. With the upper-quarter floor difference
$$
 T_m(x,u)=\sum_{m/4<j<m/2,\ (j,m)=1}
 (\lfloor jxu/m\rfloor-\lfloor jx/m\rfloor)\pmod 2,\qquad
 \delta_t F(x)=F(tx)+F(x),
$$
there are $x$ and a positive odd unit $u$ modulo $m$ with
$$
                          \delta_2\delta_5 T_m(x,u)=1
$$
if and only if $m>3$. The proof uses no conductor-eight hypothesis. In particular it supplies the sign test in [the arithmetic argument for 15](q15-arithmetic.md) when $3\mid m$ and $5\nmid m$.

We use the centered identities and the modular nonvanishing of [Mixed digits §§2–4](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/mixed-digit.md). The finite certificates for the eliminations and the small-prime range are in [check_affine5.py](check_affine5.py), independent of any search code. Use Python 3.10+ with assertions. This is a computer-assisted paper proof.

## 1. Set up the functions

First suppose $m$ is squarefree and has a prime divisor greater than 4801. Set $K=5m$. Use the notation and formulas of [the argument for 5, §3](q5.md), with $m$ here in place of $d$ there. Thus $F(x,z)=j(c,e)$ on projective coordinates of $c/e$ at $m$ and 5 respectively, where $\gcd(c,e,K)=1$. For precision, with $A_0(t)=\{t\}-1/2$ off the integers and zero there,
$$
 j(c,e)=-\tfrac12\sum_{v\mid K}\mu(K/v)v
     \sum_{i\bmod v} A_0(ci/v)A_0(ei/v+1/2)\pmod2.
$$
Each $x$ lies in $\prod_{r\mid m}\mathbb P^1(\mathbb F_r)$ with $r$ prime. All fractional linear substitutions act separately in every coordinate including at poles. Put $f(x)=F(x,0)$.

Suppose the test vanishes identically. For affine $x=5b\bmod m$ and a positive odd unit $u$ at $5m$,
$$
 f(ux)+f(x)=T_{5m}(10b,u)=\delta_5 T_m(2b,u).
$$
The first equality is the centered floor comparison. In the second, first allow multiples of 5 and then remove them. The unrestricted interval folds onto the same upper quarter by periodicity and evenness of the floor difference. All unit classes lift. Applying $\delta_2$ proves $D(x)=f(x)+f(2x)$ depends only on the zero slots on affine inputs. By the factor move it depends only on the set of slots at zero or infinity on all projective inputs. In particular
$$
 f(-x)=f(x),\quad f(4x)=f(x),\quad f(10/x)=f(x).                 \tag{1}
$$
The last identity uses the swap $F(x,0)=F(2/x,\infty)$ followed by the factor move at 5. The first is global negation on the zero slice.

We recall two boundary rules. An infinity at $r$ may be replaced by zero, multiplying all other coordinates by $r$. Also the value at infinity is the sum of all finite values. Both hold for $F$ itself. See [the factor move for $F$](q5.md) and [the infinity sum for $F$](q15-odd.md). In the latter verification the number of auxiliary primes does not matter. Here is an alternative direct calculation for the sum. Let $I_N(c,e)$ denote the raw rational expression defining $j$ at odd level $N$. For $K=rL$, $r\nmid e$, distribution over $r$ lifts gives
$$
 \sum_{k=0}^{r-1} I_K(c+kL,e)=r I_K(rc,e).
$$
Indeed at the untwisted individual level $rv$ for $v\mid L$, the sum contributes the $rv$ summand evaluated at $rc$, plus $r^2$ times the $v$ summand at $c$ minus $r$ times that at $rc$. This correction comes from the entries $i\equiv0\bmod r$ in the inner sum. The $rv$ summand at $rc$ is itself $r$ times the $v$ summand at $c$, by distribution on the second sawtooth. Subtracting the $r$ copies of the $v$ summand at $c$ and inserting the Möbius signs proves the formula. Reduce modulo two and use the factor move to identify the right side with the value at infinity.

Write $A(x)=F(x,1)$. The four-term identity and swap give
$$
 A(x)=D(1-x)+f(2-2/x),\quad F(x,2)=A(2/x),\quad F(x,\infty)=f(2/x).
$$
Negation gives the remaining slices. Two relations we need, the first from the four-term identity at the 5-coordinate 1 and the second by summing at 5, are
$$
 \begin{aligned}
 H(x)&=A(2/x)+A(-2x)+A(x-1)+A(2x/(1-x))=0,\\
 L(x)&=f(x)+f(2/x)+A(x)+A(-x)+A(2/x)+A(-2/x)=0.              \tag{2}
 \end{aligned}
$$

A function on a product is called old here if it is a sum of functions each missing at least one prime coordinate of $m$. The affine restriction of $f$ cannot be old. Indeed the infinity sum extends such a decomposition to the projective product, since each finite line has odd cardinality. The displayed slice identities would then make every slice old, hence $F$ old and also $F(x,z)+F(2x,2z)$ old. This contradicts the nonzero full mixed additive difference on the affine inputs at $K$ proved in *Mixed digits*.

## 2. Elimination to affine arguments

The following finite calculation is the key. Add ten copies of $H$ and twelve of $L$ in (2), at the transformed inputs specified below. Tuples $(a,b,c,d)$ mean $(ax+b)/(cx+d)$. Every determinant is a signed product of powers of 2 and 5, so all transformations work for every allowed $m$.

```
H
(0,1,1,0) (0,2,-5,-2) (0,2,-5,0) (0,2,-1,1) (0,2,5,-2)
(0,2,5,0) (0,4,-1,2) (1,-1,0,1) (1,0,-1,-2) (1,0,0,-2)
L
(0,1,-1,0) (1,-2,-1,0) (1,-2,0,-1) (1,0,-2,-2)
(1,0,-2,2) (1,0,-1,-2) (1,0,0,-2) (5,-4,0,-1)
(5,-2,0,-1) (5,0,0,-1) (5,2,0,-1) (5,4,0,-1)
```

After canceling in bits the result has the form
$$
 \sum_{s=2,10,50}\ \,\sum_{t\in T_s} f(s(x-t))
       +\sum_{\{u,v\}\in\mathcal E} D_{u,v}(x)=0,              \tag{3}
$$
where
$$
 \begin{aligned}
 T_2&=\{0,\pm1,\pm2,\pm5,\pm10\},\\
 T_{10}&=\{\pm4/5,\pm8/5\},\\
 T_{50}&=\{0,\pm2/5,\pm4/5\}.
 \end{aligned}
$$
Here $D_{u,v}$ means the support function $D$ evaluated on the set of slots at which the input equals either $u$ or $v$ projectively. Rational endpoints are reduced projectively even if their denominator is zero in the residue field. The 58 unordered pairs in $\mathcal E$ have the following properties.

* All finite endpoints $u$ have $30u\in\mathbb Z$ and $|u|\le10$.
* The pairs containing $10$ are exactly $\{10,\infty\},\{10,2\}$. Those containing $-10$ are their negatives.

Here are reproducible reduction instructions, implemented in \(\texttt{certificate()}\). Expand every $A$ using §1. In each argument take the two integer rows representing the numerator and denominator, divide each by its signed gcd to give a primitive row with first nonzero coefficient positive, and take the absolute ratio $w$ of the removed factors. Changing the sign does not affect $f$ or $D$. Order the rows lexicographically, replacing $w$ by $10/w$ if swapping them, by (1). For $D$ retain just the unordered pair of roots of the rows, with a constant row interpreted as infinity. For $f$ discard powers of two from $w$, adding the same $D$-term once for each discarded factor, including denominator factors. This uses $f(2y)+f(y)=D(y)$ and invariance of $D$ under unit scalings. Cancel equal terms. Every surviving $f$ has first row $(0,1)$, so applying $f(y)=f(10/y)$ once more gives exactly the affine arguments in (3). These operations use formal rows before reduction modulo any primes of $m$.

## 3. Primitive Fourier coefficients

Work in an algebraic closure of $\mathbb F_2$. Let $X$ be a primitive $m$th root of unity and $X=\prod_{r\mid m}X_r$ be its decomposition by CRT idempotents. Each $X_r$ is primitive of order $r$. Write
$$
 \widehat f(X)=\sum_{x\bmod m} f(x) X^x,\qquad a(X)=\widehat f(X^{1/2}).
$$
Exponents with denominators coprime to $m$ use modular division. At least one primitive coefficient is nonzero by §1. Indeed all frequencies missing a prime have characters independent of its slot. Fourier inversion applies since $m$ is odd, and oldness after extension of scalars descends to bits by taking a linear functional mapping 1 to 1.

Let $\epsilon$ denote the coefficient of the full product in the multilinear expansion of $D$ as a function of the zero-or-infinity indicator bits. Lower terms are old after any coordinatewise substitutions. At primitive $X$ the coefficient of $D(x)$ is therefore $\epsilon$, and the coefficient of $D_{u,v}$ is
$$
 \epsilon\prod_{r\mid m}\left(\sum_{z\in\{u,v\},\ z\text{ finite at }r}X_r^{z}\right). \tag{4}
$$
In (4), $z$ in the exponent means its reduction modulo $r$. The endpoints remain distinct because the two primitive rows have determinant a unit there. Applying the transform to $D(x)=f(x)+f(2x)$ gives
$$
                      a(X)^2+a(X)=\epsilon.                   \tag{5}
$$
Thus the values of $a$ lie in a two-element set, either the bits or the two nontrivial cube roots of unity.

For $s=2,10,50$ write $P_s(X)=\sum_{t\in T_s}X^t$. The Fourier transform of (3) gives
$$
 P_2(X)a(X)+P_{10}(X)a(X^{1/5})+P_{50}(X)a(X^{1/25})
       +\epsilon\sum_{\{u,v\}\in\mathcal E}
       \prod_{r\mid m}\left(\sum_{z\in\{u,v\},\ z\text{ finite at }r}X_r^z\right)=0.       \tag{6}
$$

## 4. When the top coefficient vanishes

Take $\epsilon=0$ and choose $X$ with $a(X)=1$. Put $Y=X^{1/5}$, still of order $m$. For bits $i,j,k$ define the polynomial
$$
 P(i,j,k;Y)=Y^{50}\big(iP_2(Y^5)+jP_{10}(Y^5)+kP_{50}(Y^5)\big).
$$
Put $b=a(X^{1/5}), c=a(X^{1/25}), h=a(X^5), k=a(X^{25})$. Equation (6) at $X,X^5,X^{25}$ implies the simultaneous vanishing of
$$
 P(1,b,c;Y),\qquad P(h,1,b;Y^5),\qquad P(k,h,1;Y^{25}).
$$
Their gcds for the sixteen assignments have the following short certificate, with the coefficient of $Y^i$ stored in bit $i$.

| Packed gcd (hexadecimal) | Multiplicity |
|---|---:|
| 1 | 12 |
| 6db | 1 |
| 11111 | 1 |
| 108421 | 1 |
| 54977495 | 1 |

The Euclidean algorithm in the checker verifies that all factors of each gcd divide at least one $Y^r-1$ for $r=1,3,5,7,9,25$. It repeatedly strips the gcd with each such polynomial until the remainder of the factorization is one. This would give $m\le25$, a contradiction.

## 5. When the top coefficient is one

Let $p>4801$ divide $m$. Fix the roots $X_r$ for $r\ne p$, put $Z=\prod_{r\ne p}X_r$, and vary $X_p$ through all primitive choices. Write $X_p=t^{30}$, using unique division within the order-$p$ group. For each of the eight possible assignments to the three $a$-values, (6) becomes a Laurent polynomial in $t$ with exponents between $-300$ and $300$. This uses the endpoint bound in §2. The exponent at the varying slot is evaluated as an ordinary integer $30z$. Other slots, including a possible slot at 3, continue to use the projective rule (4).

The coefficients of $t^{300}$ and $t^{-300}$ are, respectively,
$$
 Z^{\pm10}\left(a(X)+1+\prod_{r\ne p}(1+X_r^{\mp8})\right).
$$
Indeed the only sources are $P_2$ and the two endpoint pairs for that sign in §2. If $m=p$, these two coefficients are just $a(X)\ne0$. Otherwise the two products are nonzero and their ratio is $Z^8$ or its inverse, different from one since $Z$ has odd order $m/p>1$. Hence the two coefficients cannot vanish together.

Each assignment therefore accounts for at most 600 roots after multiplication by $t^{300}$. The union has size at most 4800, too small to include all $p-1$ possible values. No constancy of the $a$-values as $X_p$ varies has been assumed.

## 6. Small primes and repeated factors

Projection from an odd level to any divisor of the same prime support uses $x=(m/d)y$. The summand now has period $d$, and the unit restriction is unchanged. Complete periods cancel by reflection. The remaining quarter folds to the original one, for either odd residue of $m/d$ modulo four. All multipliers lift. Thus the preceding proof at squarefree levels excludes every support containing a prime greater than 4801.

For the remaining supports the checker uses the prime deletion argument from [the earlier certificate](smooth.md), implemented here using only cyclic shifts and XOR. Begin with all odd primes up to 4801 except 5. At each prime $p$ try $\delta_2\delta_5$ and the additional differences from all other remaining primes on $T_p$. When this is nonzero, no missed support contained in the remaining list can include $p$. Indeed projecting to $p$ by $x=(m/p)y$ adds exactly the differences at the other prime factors by inclusion-exclusion and the same quarter folding. Any extra differences preserve identical vanishing. The checker uses an odd primitive root lift $u$ at $p$, indexes unit arguments modulo signs in generator order, and builds the test by XOR of the rotations for each quarter position. Successive descending passes give
$$
             645\longrightarrow48\longrightarrow4\longrightarrow3
                 \longrightarrow1\longrightarrow1,
$$
leaving only 3. At level 9 take $x=1,u=5$. The four bits at $1,2,5,10$ are $0,0,1,0$, giving a successful test, which also handles every higher power of 3. At 3 itself every unit acts by a global sign on an even function, so the test vanishes. This proves the theorem.

## 7. Consequence for the 15 family

If $3\mid m$, $5\nmid m$ and $m>3$, a missed witness for $Q=15v^2$ under the hypotheses of [the arithmetic transfer](q15-arithmetic.md) would force the test of this note to vanish, already by the base comparison. This contradiction holds for both parity classes of even $P$ and for every power of two in the index. When neither 3 nor 5 divides $m$, the required simultaneous test has an additional difference by 3. Equation (6) alone does not address that case.
