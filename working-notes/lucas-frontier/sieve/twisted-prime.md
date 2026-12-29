# A prime times a cofactor with unrestricted exponents

**Proof draft for independent review.** For nonzero coprime integers $P,Q$ with $P^2>4Q$, put $U_0=0$, $U_1=1$ and $U_{k+2}=PU_{k+1}-QU_k$. A witness first appears as a prime divisor of $U$ at the specified positive index, outside the discriminant, with odd valuation.

**A general real-root family.** For each fixed $Q$, take any sufficiently large $|P|$ with $(P,Q)=1$. Then all sufficiently large indices $2^b p^a$ have a witness, where $p$ is any odd prime, $a\ge1$ and $b\ge0$. This follows from the criterion below at $h=1$ since the real place with $|\beta/\alpha|<1$ carries a fraction tending to one as $|P|$ grows. More precisely, with the larger root first, the finite share is $\log|Q|/(2\log\alpha)$ for irrational roots and $\log|\beta|/\log\alpha$ for integral roots. The threshold on the index may depend on the sequence.

**Example with three fixed primes.** For $U_n=5^n-4^n$, all sufficiently large $n=2^b3^c5^d p^a$ have witnesses, with $b,c,d\ge0$, $a\ge1$ and $p>5$ any prime. This includes the case $a=1$. The proof uses an odd class number in a field of degree at most eight.

**Other examples.** For each of
$$
 (P,Q)=(7,12),\qquad (13,32),\qquad (21,4)
$$
there is a witness at **every sufficiently large**
$$
 n=2^b3^c p^a,\qquad b,c\ge0,\quad a\ge1,\quad p\ge5\text{ prime}. \tag{1}
$$
There is one threshold per sequence. All four parameters may vary together. For $(7,12)$ this says that $4^n-3^n$ has a prime of order $n$ for the ratio $4/3$ occurring to odd valuation. The same example also allows $5^c$ in place of $3^c$, with $p$ any odd prime different from 5.

**Idea.** One might try to approximate a square root of the full cyclotomic factor. Even one extra prime can double the degree. Instead work over the field of the extra roots of unity. In that field a single factor has to be a square under a class-number condition. At a suitable finite place the root of unity has absolute value one, so it does not change the quality of the approximation. All the repeated primes contribute to the quality, regardless of which prime repeats.

![In an example the degree drops by half after adjoining a cube root of unity.](twisted-prime.svg)

## 1. General criterion

Normalize $P>0$ by alternating signs. Let $\alpha,\beta$ be the roots in **either** order. For odd squarefree $h\ge1$ put $K=\mathbb Q(\alpha,\zeta_h)$ and $x=\beta/\alpha$. Use the product formula, with ordinary real absolute values, squared complex moduli and $|u|_v=(N\mathfrak p)^{-v_{\mathfrak p}(u)}$ at finite places. Divide all logarithms by $[K:\mathbb Q]$. At places with $|x|_v<1$ assign weights
$$
 w_v=-\log |x|_v/[K:\mathbb Q],\qquad W=\sum_{|x|_v<1} w_v .
$$
By the product formula $W$ equals the total positive logarithmic weight at the other end. It is positive, independent of $h$ and unchanged upon reversing the roots.

**Claim.** Fix $\epsilon>0$. Let $p$ be an odd prime not dividing $h$ and set
$$
 n=p h\,2^u t,\qquad u=0\text{ or }1,\quad
 \operatorname{rad}(n)=2^u p h,\qquad t=n/\operatorname{rad}(n).
$$
Thus $t$ contains all extra copies of the primes, including any extra twos. Assume that for every subset of the small places of total weight $w$,
$$
 \max(w,W-w)\ge(3/4+\epsilon)W. \tag{2}
$$
If $h>1$, also assume $Q$ is even and the ordinary class number of $K$ is odd. Then for all sufficiently large $p$ and $t$ there is a witness. Both lower bounds depend only on the sequence and $\epsilon$, even if $h$ varies.

Condition (2) is equivalent to one place carrying at least $(3/4+\epsilon)W$. Otherwise every single weight must be at most $(1/4-\epsilon)W$ under (2), and accumulating them until the sum first exceeds this bound contradicts (2). In particular for integer roots, $h$ cannot have three distinct primes under this condition. At any finite rational prime the unramified part of the cyclotomic conductor would still contain two odd primes. Its unit group is noncyclic, so the cyclic Frobenius subgroup has index at least two. The weight would split equally over at least two places. The same splitting occurs at infinity.

For fixed $h$, one can replace these two lower bounds by **all sufficiently large $n$**, whenever the other conditions hold with some fixed $\epsilon>0$. Bounded $p$ leaves fixed prime support. Bounded $t$ leaves finitely many fixed multiples of a prime. Both are covered by [the earlier height argument](free-prime.md). In particular $p$ need not itself be repeated.

## 2. Why one factor is a square

Let $\xi$ be a primitive $2^u h$th root of unity in $K$. Write $d=(p-1)/2$, $z=\xi x^t$ and $F(X)=1+X+\cdots+X^{p-1}$. The homogeneous factor at $n$ satisfies
$$
 C_n=\Phi_{\operatorname{rad} n}(\alpha^t,\beta^t)
     =\prod_{\xi} D_\xi,\qquad
 D_\xi=\alpha^{2dt}F(\xi x^t),
$$
where the product runs through all primitive $2^u h$th roots. This is the factorization by products of primitive roots of coprime orders. All factors are algebraic integers.

Suppose a witness is missing. We may assume $n>12$ and $p$ larger than every prime dividing $P\Delta$, where $\Delta=P^2-4Q$. If $h>1$ there are two odd prime factors. By [the return argument](return-rank.md), every prime dividing $C_n$ is off the index and occurs to even order. More explicitly an odd index prime would have rank the complementary index, greater than two, and the return theorem gives a witness there at $n$. Two is excluded by the order test. If $h=1$ and $4\mid n$ the same argument applies. In the prime-power and twice-prime-power cases an old $p$ would require $p\mid P\Delta$, and the odd part is too large for two. Thus $C_n$ is a positive square by the real-root factorization. For $h=1$ this already makes $F(z)$ a square.

For $h>1$, at any place over a prime dividing $C_n$, both roots are units and the residue characteristic avoids $n$. At most one $D_\xi$ vanishes there. Indeed $\xi x^t$ would have order $p$, so the quotient of two possible $\xi$ would have order dividing both $p$ and $2^u h$. Distinct roots of this latter order stay distinct. Hence **each** $D_\xi$ has even valuation everywhere at finite places.

At a dyadic place, $\alpha$ and $\beta$ are integral with sum odd and product even. Exactly one is a unit. For $t\ge2$ the factor $D_\xi$ is congruent modulo four either to $\alpha^{2dt}$ or to $\xi^{2d}\beta^{2dt}$, each a square of a local unit in its case. Thus adjoining its square root is unramified or split there, by dividing by that square and using the polynomial $T^2-T-(u'-1)/4$ for a unit $u'\equiv1\bmod4$. Odd places are unramified by the even valuations. The field has no real places since $h>1$. Odd class number excludes a nontrivial unramified quadratic extension by the Hilbert class field theorem. Thus $D_\xi$ and $F(z)$ are squares in $K$.

## 3. A bound uniform in the cofactor field

If $F(z)=y^2$ in $K$, the series
$$
 f(X)=(1-X)^{-1/2}(1-X^p)^{1/2}
$$
takes value $\pm y$ at the small places, since $|z|_v=|x|_v^t$. The convergence threshold is uniform. At finite places above two, a positive valuation of $x$ is at least that of 2 since $Q$ is even and the other root is a unit (if $h=1$ and $Q$ odd there is no such place). At infinite places the two possible root moduli are fixed. By (2) there is a sign $\sigma$ for which equality $f(z)=\sigma y$ holds at places of total weight at least $(3/4+\epsilon)W$.

Take $b'=\lfloor(p-1)/4\rfloor$, $a'=b'+d$. Use both adjacent Padé pairs $(A,B)$ of [the prime-square proof, §2](square-index.md#2-two-independent-padé-approximations). Each has degrees at most $a',b'$ respectively and $A-Bf$ vanishes through at least order $s=a'+b'-1=p+O(1)$ at zero. This uses $f(X)=(1-X)^{-1/2}+O(X^p)$. The determinant is a nonzero monomial, so one $A(z)-\sigma y B(z)$ is nonzero.

We need coefficient bounds exponential in $p$, since $t$ can grow very slowly. For a pair with parameters $(a,b)$, multiply the unscaled denominator polynomial there by $\binom{a+b}b$. Its coefficient of $X^i$ becomes
$$
 (-1)^i\binom{a+b-i}a\binom{a+1/2}i .
$$
Each generalized binomial here has denominator dividing $4^i$ by expanding $(1+X)^a(1+X)^{1/2}$. The same denominator bound holds in the numerator polynomial by convolution with $(1-X)^{-1/2}$. Thus a further common multiple $4^a$ suffices, and both integer polynomials have coefficient sizes $\exp(O(p))$ by the binomial bounds. This rescaling leaves the determinant a nonzero monomial.

Now apply the product formula to the nonzero expression. At matching places the total contribution is at most $-st(3/4+\epsilon)W+O(p)$. Indeed at infinite places the power series tails are bounded by geometric series with coefficient factor $\exp(O(p))$, and at finite places $4^i[X^i]f$ is integral, costing at most $s\log4$ in the normalized sum. All other places together contribute at most $a'tW+O(p)$ by
$$
 |y|_v^2=|F(z)|_v\le \max(1,|z|_v)^{p-1}
$$
at finite places, with an additional factor $p$ or $p^2$ at infinite ones, and $\deg B+d\le a'$. Normalization by the field degree makes all error bounds independent of $h$. Thus
$$
 0\le t W\big(a'-s(3/4+\epsilon)\big)+O(p).
$$
The bracket is $-\epsilon p+O(1)$, impossible for sufficiently large $p,t$. This proves the criterion.

## 4. Checking the examples

For $h=1$ the argument allows either orientation also in [the prime-square test](square-index.md). In particular for integer roots put $M=\max(|\alpha|,|\beta|)$. It suffices that **either** root's absolute value have no unitary divisor in $[M^{1/4},M^{3/4}]$. Choose that root for $\beta$. Its prime powers contribute their logarithms as indivisible weights, and the real place supplies the remainder of $\log M$ if it is positive. For instance $(P,Q)=(2,-15)$ has roots $5,-3$. Reversing them puts all small weight at 5 and settles the case left open by the forward test.

For $(7,12)$ take $\alpha=3,\beta=4$. At $h=3,5$, two is inert in $\mathbb Q(\zeta_h)$ by its order modulo $h$, so there is still only one small place. Both fields have class number one by Minkowski's bound. For $h=3$ the bound is $2\sqrt3/\pi<2$ and for $h=5$ it is $(4/\pi)^2(4!/4^4)\sqrt{125}<2$. This proves both assertions for $(7,12)$, including arbitrary exponents of 2.

For the two irrational examples take the larger root for $\alpha$. In the two rows $Q$ is a power of two, and for $h=1,3$ there is precisely one small finite place. Indeed 2 splits in the real quadratic field by the two distinct roots modulo two. Only one prime divides $\beta$ and it remains a single prime on adjoining $\zeta_3$ since $X^2+X+1$ is irreducible over $\mathbb F_2$. Thus $W=\log\alpha$, the normalized finite weight is $\tfrac12\log Q$ and the remaining weight is at one infinite place.

| $(P,Q)$ | $\alpha$ | $\mathbb Q(\alpha)$ | Reason for (2) |
|---|---|---|---|
| $(13,32)$ | $(13+\sqrt{41})/2$ | $\mathbb Q(\sqrt{41})$ | $32>\alpha^{3/2}$ |
| $(21,4)$ | $(21+5\sqrt{17})/2$ | $\mathbb Q(\sqrt{17})$ | $4<\sqrt\alpha$ |

For $h=3$ in the irrational examples, take $L=\mathbb Q(\sqrt D,\zeta_3)$ for $D=41,17$. The real quadratic base field $F=\mathbb Q(\sqrt D)$ has narrow class number one. Indeed Minkowski's bound $\sqrt D/2$ leaves only 2 and possibly 3. A prime over 2 is principal by the norm of $(7+\sqrt{41})/2$ or $(5+\sqrt{17})/2$ respectively, and 3 is inert. The units $32+5\sqrt{41}$ and $4+\sqrt{17}$ have norm $-1$, so all signs occur. In $L/F$ just the unique prime over 3 ramifies at finite places.

Use the following standard consequence of class field theory. If $F$ has odd narrow class number and $L/F$ is quadratic with exactly one ramified finite prime, then $L$ has odd ordinary class number. Otherwise the ordinary class group of $L$ has a nontrivial quadratic character fixed by the involution, by orbit counting on the odd number of nontrivial quadratic characters. The corresponding unramified quadratic extension $E/L$ is Galois over $F$ by naturality of class field theory. Its group over $F$ has order four, hence is abelian. Inertia at the one ramified finite prime has order two, since $E/L$ is unramified. Its fixed field is a quadratic extension of $F$ unramified at all finite places. This contradicts odd narrow class number. For fields without real places, ordinary and narrow class numbers agree, so one can iterate this argument.

**Three fixed primes and one moving prime.** For $(P,Q)=(9,20)$, take $\alpha=4,\beta=5$, so $U_n=5^n-4^n$. This time $h$ may be any divisor of 15. There is exactly one prime above 5 in every $\mathbb Q(\zeta_h)$. Indeed 5 is inert in $\mathbb Q(\zeta_3)$ and totally ramified upon adjoining $\zeta_5$ there, by the Eisenstein polynomial $\Phi_5(1+X)$. The only new finite ramification is at 5. The extension of degree four is cyclic, so along its two quadratic steps the preceding argument gives odd class number. The other three values of $h$ have already been covered. Thus all the small weight is at a single place, proving the claim at all sufficiently large $2^b3^c5^d p^a$ for $p>5$ prime and $a\ge1$. The case with no additional prime follows from fixed support.

In fact the same reasoning works for roots $\alpha,\beta$ that are coprime integers with $\alpha$ even, $\beta$ of the form $\pm5^k$ for $k\ge1$ and $|\beta|>|\alpha|$. More generally one can replace the fixed prime 3 here by any fixed odd prime $r\ne5$ for which 5 generates the units modulo $r$ and $\mathbb Q(\zeta_r)$ has odd class number. Use $h\mid5r$ and exclude $r,5$ from the variable odd prime. No infinitude assertion about such $r$ is needed.

**Two more coefficient classes.** For $(23,128)$ the larger root is $\alpha=(23+\sqrt{17})/2<14$. Both 2 and 17 generate the units modulo 3 and modulo 5. For $h=3$ or $5$, each remains a single prime in $\mathbb Q(\zeta_h)$. Adjoining $\sqrt{17}$ ramifies only over 17 at finite places, so the same quadratic argument gives odd class number. Over $\mathbb Q(\sqrt{17})$ the prime dividing $\beta$ remains a single prime since its residue field is $\mathbb F_2$ and $\Phi_h$ is irreducible there. The weight condition follows from $128>14^{3/2}$. Thus both (1) and its variant with 5 replacing 3 hold.

One can sometimes remove the even-$Q$ assumption at $h=3$. Let the roots be coprime odd integers with $|\beta|=3^k>|\alpha|$, $k\ge1$. This includes $(P,Q)=(14,45)$, with roots 5 and 9. We claim (1). All the small weight is at 3. For $h=1$ use the criterion directly. At $h=3$ follow §2 through the even valuations of $D_\xi$. At two $x^t\equiv\pm1\bmod4$, so $F(z)\equiv F(\eta)\bmod4$ with $\eta=\pm\xi$ of order 3 or 6. Since $p\equiv\pm1\bmod6$, $F(\eta)$ is either 1 or $-\eta^{-1}$. Both are squares up to sign in $\mathbb Q(\zeta_3)$ since every cube root of unity is a square. Thus for one choice of sign adjoining a square root of $\pm D_\xi$ is unramified. As in §2 it follows that $F(z)$ or $-F(z)$ is a square in the field. The negative case is impossible at the unique prime above 3, where $z$ reduces to zero and $-1$ is a nonsquare in $\mathbb F_3$. Now apply §3.

## 5. Two moving primes

The bounds in §3 are uniform enough to allow $t=1$ for some sequences. Take integer roots $\alpha,\beta$ with $4\mid\alpha$, $|\beta|=5^k>|\alpha|$ and $\gcd(\alpha,\beta)=1$. For primes $r\ne 2,5$ such that 5 generates the units modulo $r$ and $\mathbb Q(\zeta_r)$ has odd class number, consider
$$
 n=2^b5^c r^d p^a,\qquad a\ge1,\quad b,c,d\ge0,\qquad
 p\text{ an odd prime different from }5,r .
$$
The conclusion holds for all sufficiently large $p$, **uniformly in $r$ and the exponents**, provided
$$
 |\beta|^t>2^{11},\qquad t=n/\operatorname{rad}(n).
$$
For example take $\alpha=4,\beta=5^5$. Then the condition holds at every $t$, even for squarefree $rp$. For $4,5$ it suffices to have $t\ge5$. The restrictions on $r$ are substantive.

Indeed (2) holds with all weight $W=\log|\beta|$ at one place above 5, and the dyadic square congruence in §2 holds even at $t=1$ since $4\mid\alpha$. For either Padé pair with parameters $a_0,b_0$, the cleared coefficients of $B$ have size at most
$$
 4^{a_0} 2^{a_0+2b_0}
 \le 2^{11p/4+O(1)}
$$
by §3. Indeed for large $p$ we have $b_0\ge1$. Replacing $\binom{a_0+1/2}i$ by $\binom{a_0+b_0}i$ makes the product of the two binomial factors exactly $\binom{a_0+b_0}{b_0}\binom{b_0}i$. The convolution costs at most a further factor $a_0+1$ in $A$. There is no tail penalty at 5. The product-formula upper bound in §3 is therefore
$$
 -(p/4+O(1))t\log|\beta| + (11p/4)\log 2 + O(\log p).
$$
This is negative for all sufficiently large $p$, uniformly since the allowed values of $t\log|\beta|$ form a discrete set separated from $11\log2$.

## Checks

Run `python3 -B audit_twisted_prime.py` with SymPy. [The checks](audit_twisted_prime.py) include 450 exact norm products via resultants, 434 Padé orders with the smaller common denominator, and the real quadratic norm calculations in §4. The checks do not give an effective numerical threshold.

**Status.** Paper argument pending independent review, without a priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
