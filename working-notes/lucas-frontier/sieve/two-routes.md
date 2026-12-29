# Two necessary conditions for a returning prime

**Preliminary arguments for review.** We use the [four-slope draft](crossings.md) and the [old-prime sign equation](windows.md). Neither route below settles the remaining case. They use different information. The first sees the actual coefficients. The second uses only the factorization of the index.

Assume $P,Q$ coprime nonzero integers, $Q\equiv2\bmod4$, $\Delta=P^2-4Q<0$. Write $\alpha,\beta$ for the roots of $X^2-PX+Q$, $\gamma=\alpha/\beta$, $U_i=(\alpha^i-\beta^i)/(\alpha-\beta)$ and $V_i=\alpha^i+\beta^i$. Suppose $N$ has at least two distinct odd prime factors and every prime in $N$ occurs at least twice. Let $n=N$ or, for odd $N$, also $n=2N$. Let $q$ be the largest prime of $N$, $e=v_q(N)$, $h=N/q^e$, $H=n/q^e$.

Suppose **no witness** at $n$, meaning no prime away from $\Delta$ occurs to odd order in $U_n$ without dividing an earlier positive-index term. By the linked drafts the only remaining case is a returning prime $q$ with odd valuation in the homogeneous cyclotomic factor $A_n=\Phi_n(\alpha,\beta)$. Indeed the zero local bit is excluded by the four-slope argument. The reduced ratio has order $H>2$ at $q$, so $q\nmid Q\Delta$ and $H\mid q\pm1$.

![The residue test excludes an example after passing the initial congruence. The sign test combines equal patterns at different speeds.](two-routes.svg)

## 1. Which primes can return?

Put $q^*=(-1)^{(q-1)/2}q$, $r=\operatorname{rad}(n)$, $D=n/r$ and $b=\operatorname{rad}(H)=r/q$. Under failure,
$$
 q^*\equiv1\pmod{\operatorname{lcm}(8,2H)}. \tag{1}
$$
Every prime divisor of $P Q\Delta U_D V_D$ is a quadratic residue modulo $q$. More generally the same holds for all prime divisors of
$$
 U_{Dd}\qquad(d\mid q-1\ \text{or}\ d\mid q+1,\quad b\nmid d). \tag{2}
$$

**Why test earlier terms?** At their primes the two arguments in a cyclotomic polynomial often become equal, opposite or interchanged. Its value then has a known square class.

By the order argument and failure, $A_n=\pm q z^2$ for a nonzero integer $z$. On the other hand $A_n=\Phi_r(\alpha^D,\beta^D)\equiv1\bmod8$. Indeed the polynomial defining the roots has distinct roots modulo two, so we may take one odd and one even root over the 2-adics. The even root to power $D\ge3$ vanishes modulo eight and the odd root occurs to the even power $\varphi(n)$. Thus $A_n=q^* z^2$ with $q^*\equiv1\bmod8$. This handles 2. For odd $\ell$, a nonzero square value of $A_n\bmod\ell$ forces $(\ell/q)=1$ by quadratic reciprocity.

At $\ell\mid Q$ use $P^{\varphi(n)}$. At other odd primes dividing $P\Delta U_D V_D$, the two arguments $\alpha^D,\beta^D$ are equal or opposite in the residue field. Since $r$ has two distinct odd prime factors, $\Phi_r(1)=\Phi_r(-1)=1$ and $4\mid\varphi(r)$. Hence the value is $Q^{\varphi(n)/2}$, a nonzero square. This includes ramified primes by evaluation in the residue field.

In particular $Q$ and $-\Delta$ are squares modulo $q$, both being positive integers. Put $\epsilon=(-1)^{(q-1)/2}$. Frobenius fixes the roots if $\epsilon=1$ and interchanges them otherwise. Choose $\sqrt Q$ in the prime field. Then $\alpha/\sqrt Q$ raised to $q-\epsilon$ is one, and its square is $\gamma$. Thus $H\mid(q-\epsilon)/2$, proving (1).

For (2), $q\nmid U_{Dd}$ since $\gamma^D$ has order $b$ at $q$. Primes dividing $b$ already satisfy the assertion by (1) and reciprocity. At any other odd prime $\ell\mid U_{Dd}$ away from $Q$, let $x=\gamma^D$ in the residue field. Since $x^d=1$ and $b\nmid d$, $\Phi_b(x)\ne0$ as $\ell\nmid b$. Use
$$
 A_n=\beta^{D(q-1)\varphi(b)}\frac{\Phi_b(x^q)}{\Phi_b(x)}
 \quad\text{in the residue field}.
$$
For $d\mid q-1$ the ratio is one, and for $d\mid q+1$ it is $x^{-\varphi(b)}$ by reciprocity of $\Phi_b$. In both cases the result is $Q^{\varphi(n)/2}$ because $x^{q\mp1}=1$ respectively and $\varphi(b)$ is even.

**Checks and limitation.** The [example at 37](crossings.md#6-why-the-old-prime-exception-matters) fails modulo eight. At 241, $P=5831$ is divisible by 7 and $7^{120}\equiv-1\bmod241$. A useful harder example is $P=41,Q=622,N=9\cdot73^2$. Modulo 73 the first nine positive terms are $1,41,37,32,52,40,29,34,0$. The prime divisors of $P Q\Delta V_2$ are $2,3,19,23,41,269,311$, all residues. But $5\mid V_3=P(P^2-3Q)$ and $5^{36}\equiv-1\bmod73$. Since $3\mid D=219$ with odd quotient, $V_3\mid V_D$. The longer test succeeds. We have no proof that a nonresidue must occur among these primes in general.

## 2. How many sign patterns would have to be missing?

Take $q>100000$, $a=\operatorname{rad}(h)$, so $3\le a\le\sqrt{q+1}$. For each $2\le j\le e$ put $m=q^j$, $M=m/q$. Let $D_j$ be the new sign deficiency in [the earlier criterion, §4](windows.md#4-what-would-have-to-go-wrong-at-every-higher-power). This subscripted dimension is unrelated to the integer $D$ in §1. We obtain the following proposed strengthening under failure
$$
 D_j\ge 2(q-1)-12\sqrt{aq}>1.32q. \tag{3}
$$
For any positive integer $T$ with $aT^4<M/2$ we also obtain
$$
 D_j\ge(\tau(T)-1)\big(q-1-4\sqrt{aq}\,\sigma(T)^2\big), \tag{4}
$$
where $\tau$ counts divisors and $\sigma$ sums them. Even taking $T$ fixed and arbitrarily highly divisible gives $D_j/q\to\infty$ along any hypothetical sequence of failures with $q\to\infty$.

**Idea.** The earlier bound used shifts of one word. Many different fibers carry exactly the same word. Multiplication shifts those copies at different speeds, so we can extract several independent vectors at most frequencies.

### A repeated word

Use the binary vector $B_m$ of [the old-prime equation (1)](windows.md#1-what-a-missing-witness-would-imply). Reduce its cutoff modulo $am$ and fold by reflection to $0\le K\le(am-1)/2$. Full periods and reflected parts cancel by pairing opposite positions. Equivalently count the signed positions $|z|\le K$ with $(z,a)=1$ in a given unit class modulo $m$.

No unit multiple of the support can lie entirely in $[-M,M]$ modulo $m$. Otherwise test at that multiplier and an odd nonsquare $r_0<q$. All floor signs vanish while the local bit is one. Such a nonsquare exists, since if all odd representatives were squares then all even ones would be nonsquares, yet multiplying an odd number in $(q/3,2q/3)$ by 3 gives an even representative. Thus $K>M$. Also
$$
 am/2-K>M/2\ \ (a\text{ odd}),\qquad am/2-K>2M\ \ (a\text{ even}).
$$
Indeed the omitted positions between $K$ and $am-K$ give the same vector. Double them in the odd case. In the even case their offsets from $am/2$ are even since $a$ is squarefree and $am/2$ odd, so use the inverse of 2 modulo $m$.

Take unit multiples $y$ of $a$ in $(0,M/2)$, meaning $q\nmid y$. With $u(n)=[(n,a)=1]$,
$$
 f_y(t)=B_m(y+tM)=\sum_{\substack{L\le n\le R\\n\equiv t\bmod q}}u(n),\qquad
 L=-\lfloor(K+y)/M\rfloor,\quad R=\lfloor(K-y)/M\rfloor .
$$
There is at most one break in these two endpoints as $y$ increases. If $K\bmod M<M/2$ only $R$ can change, otherwise only $L$ can. On either piece write $f=f_y$ and $F(X)=\sum_{t=0}^{q-1} f(t)X^t$ over $\mathbb F_2$.

### Why the word has variation away from zero

First $f$ cannot be constant. Otherwise comparing it with its shift by $a$ makes the integers coprime to $a$ in $[L,L+a-1]$ and $[R+1,R+a]$ match modulo $q$. All matching displacements are the same multiple $vq$ since $2a<q$. Translation by $vq$ therefore preserves the units modulo $a$, forcing $a\mid v$ by the Chinese remainder theorem. The length $R-L+1$ is between 1 and $aq$, so $v=0$ or $a$. The former would leave no coprime integer in $[L,R]$ (take its first such integer), although it contains $-1$. The latter would leave none in $[R+1,L+aq-1]$ by the same argument. This interval contains $(aq-1)/2$ for odd $a$ or $aq/2-2$ for even $a$, coprime to $a$ by the bounds on $K$ and squarefreeness.

In fact $f$ cannot be constant just on $t\ne0$. The interval is symmetric or has one extra negative endpoint $-w$. If symmetric, its value at zero is zero by pairing opposite multiples of $q$ and using $u(0)=0$. To exclude a constant **one** away from zero in either case, divide $1,\ldots,q-1$ at the at most two changes of summation limits for $n=t+lq$. A piece has length at least $a$. Sum there over $a/c$ positions of stride $c=(2,a)$. Each fixed $l$ contributes zero modulo two, since modulo the odd part we traverse all residues and the parity condition, if any, stays fixed. The number of positions is odd. Thus the purported constant is zero.

Only a single one at zero remains possible. This requires the extra endpoint with $w=qv$ and $(w,a)=1$. Then for $1\le t<q$ we have $\sum_{l=-v}^{v-1}u(t+lq)=0$ modulo two. By periodicity modulo $a$ this holds at every integer. Subtract the identity at $t+q$ to see that $2vq$ is a period of $u$, impossible since the odd part of $a$ exceeds one and $(w,a)=1$.

It follows that $F$ is nonconstant on the nonidentity $q$th roots in the algebraic closure of $\mathbb F_2$. Otherwise subtracting that value would give a multiple of $1+X+\cdots+X^{q-1}$.

### A short rational expression

Put $b_0=\lfloor K/M\rfloor$. Modulo $X^q-1$, $(1+X^a)F(X)$ is supported in the two endpoint intervals above, within $a$ of $\pm b_0$. For $H_0=\lfloor\sqrt{q/a}\rfloor$ two of the $H_0+1$ points $ib_0\bmod q$, $0\le i\le H_0$, are within circular distance $q/(H_0+1)$. Thus for some $1\le d\le H_0$, the exponents after substitution $X\mapsto X^d$ have representatives of absolute value at most $q/(H_0+1)+aH_0\le2\sqrt{aq}$. On nonidentity roots we have
$$
 F(X^d)=R_0(X)=P_0(X)/(1+X^{ad})
$$
with numerator and denominator Laurent polynomials in that range. The denominator never vanishes there. Each value is attained at most $4\sqrt{aq}$ times by the polynomial root bound, as $R_0$ is nonconstant.

### Counting dimensions by frequency

All vectors $B_m(i\,\cdot)+\mathbf1$ for unit $i$ belong to $C_m^\perp$ by the old-prime equation. Translation by $1+M$ sends the position $y+tM$ to $y+(t+y)M$ modulo $m$. It has order $q$ and is diagonalizable over the algebraic closure in characteristic two. For a nonidentity $q$th root $\omega$ the functionals
$$
 v\longmapsto \sum_{t=0}^{q-1}v(y+tM)\omega^{t/y}
$$
use inverses modulo $q$ in the exponent. They pick out a single frequency, different for each $\omega$, and kill the constant part. These nonconstant eigenspaces in $C_m^\perp$ together have dimension $D_j$ by the fiber decomposition in the linked draft. Extension of scalars preserves rank. Whenever the products $iy$ are all on one word piece the evaluation matrix is
$$
 \big(F(\omega^{1/(iy)})\big)_{y,i}
$$
by replacing $t$ by $it$. Consequently its ranks summed over $\omega$ are at most $D_j$.

Among $a,2a,4a,8a,16a$ three consecutive entries lie on one piece. Take rows $y_0,2y_0$ starting there and columns $1,2$. The matrix has rows $(z,\sqrt z)$ and $(\sqrt z,\sqrt[4]z)$ with $z=F(\omega^{1/y_0})$. Its rank is two except at zero and one, with losses two and one respectively. The root bound gives (3).

For (4) choose $c_0=1$ or $T^2$ so that $[c_0a,c_0aT^2]$ stays on a single piece. The intervals touch at one point and at most one straddles the break. Take rows $y=c_0aT/u$ and columns $i=T/v$ for $u,v\mid T$. Reparametrizing the nonidentity roots gives entries $R_0(X^{uv})$. If $R_0$ tends to a nonzero constant at infinity, subtract that constant from every entry at a cost of at most one in rank. The resulting rational function has leading term $c_1 X^k$ at infinity with $k\ne0$. The determinant is nonzero as a rational function. Indeed the largest exponent among its permutation products uniquely maximizes $k\sum_u u\pi(u)$ by strict rearrangement.

Clear denominators by the product over all pairs. The resulting Laurent polynomial has exponent width at most $4\sqrt{aq}\sum_{u,v\mid T}uv=4\sqrt{aq}\,\sigma(T)^2$. Hence at most that many roots can lose the determinant, proving (4).

**Reproduction.** Run the following with Python 3.10 or later and SymPy. The [audit](audit_routes.py) checks the examples, a sample of cyclotomic evaluations in prime fields and the word and endpoint claims at small parameters. [Output](audit_routes.txt). These checks do not verify the dimension argument.

~~~sh
python3 -B audit_routes.py | diff - audit_routes.txt
~~~

**Limit.** A growing lower bound on the deficiency required for failure only helps if we can bound the actual deficiency from above. Its ambient space already has dimension $(q-1)^2/2$ at $q^2$. Neither (3) nor (4) closes that gap. These arguments are preliminary, unformalized and depend on the earlier drafts. They concern [Granville, §7](https://arxiv.org/abs/1212.6306). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments and writing.
