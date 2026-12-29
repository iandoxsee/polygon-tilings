# Squares of primes when one sign has enough weight

**Proof draft.** Let $P,Q$ be nonzero coprime integers with $P^2>4Q$, changing the sign of $P$ so the roots of $X^2-PX+Q$ satisfy $\alpha>|\beta|$. Write $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$. At **both** $p^2$ and $2p^2$ for all sufficiently large primes $p$, some prime first divides $U$ there with odd valuation, outside the discriminant, under the following sufficient condition.

| Characteristic roots | Condition |
|---|---|
| Irrational | No unitary divisor of $\lvert Q\rvert$ belongs to $[\sqrt\alpha,\alpha^{3/2}]$. |
| Integral | No unitary divisor of $\lvert\beta\rvert$ belongs to $[\alpha^{1/4},\alpha^{3/4}]$. |

Here a unitary divisor $u$ of a positive integer $N$ means $u>0$, $u\mid N$ and $\gcd(u,N/u)=1$. For a prime power only 1 and the prime power itself need to be tested. The threshold depends on the sequence. These conditions include all sufficiently large $P$ for each fixed $Q$, and also some sequences with a large smaller root. For example $P=2,Q=-11$ gives $\alpha=1+2\sqrt3$ and $\alpha^{3/2}<11$. The conditions are sufficient only. For $P=2,Q=-15$, the roots are $5,-3$, and the divisor 3 lies in the indicated interval. The [reversed-root test](twisted-prime.md#4-checking-the-examples) settles this example since 5 is prime. The diagram shows just the original orientation.

![For the two example sequences, the guaranteed shares are 80.1% and 68.3%.](square-index.svg)

## 1. The extra information in a prime index

Write $h=(p-1)/2$ and $z=(\beta/\alpha)^p$. For $n=p^2,2p^2$ respectively let $e=1,-1$. The homogeneous cyclotomic factor is
$$
 C_n=\alpha^{2ph}\frac{1-(ez)^p}{1-ez}.
$$
If $C_n=Y^2$, then $y=Y/\alpha^{ph}$ satisfies $y^2=(1-(ez)^p)/(1-ez)$. Thus around zero the desired square root is indistinguishable through degree $p-1$ from the fixed function
$$
 g(X)=(1-X)^{-1/2}.
$$
For this function we can produce *two* approximations with no common value at any nonzero point. This bypasses the final rational-root bound in the [general repeated-part argument](balanced-pade.md).

## 2. Two independent Padé approximations

For integers $a\ge b\ge0$, there are integer polynomials $A,B$ of degrees at most $a,b$, with $B(0)\ne0$, coefficient sizes $\le\exp(O((a+1)\log(a+2)))$, and **exact** order $a+b+1$ at zero of $A-Bg$.

Here is a direct construction. Write $c_j=(1/2)_j/j!$ for the coefficient of $X^j$ in $g$, using rising factorials. Take
$$
 B_j=(-1)^j\binom bj\frac{(-1/2-a)_j}{(-a-b)_j},\quad 0\le j\le b,
$$
and let $A$ truncate $Bg$ through $a$. For $k=a+1,\ldots,a+b$, the convolution divided by $c_k$ is
$$
 \sum_{j=0}^b (-1)^j\binom bj
 \frac{(-1/2-a)_j}{(1/2-k)_j}
 \frac{(-k)_j}{(-a-b)_j}.
$$
The ratios are polynomials in $j$ of degrees $k-a-1$ and $a+b-k$. Indeed $(u+m)_j/(u)_j=(u+j)_m/(u)_m$ for nonnegative $m$ when the denominators are nonzero. The sum is a $b$th finite difference of a polynomial of degree at most $b-1$, hence zero. Clearing denominators with $2^b(a+b)!4^a$ gives the claimed bound.

For exactness, $c_j$ is the $j$th moment of the positive measure $dx/(\pi\sqrt{x(1-x)})$ on $(0,1)$ by the beta integral. If $[X^k] (Bg)$ vanished from $a+1$ through $a+b+1$, the polynomial $x^bB(1/x)$ would be orthogonal to every polynomial of degree at most $b$ against that measure times $x^{a+1-b}$. Taking itself gives a contradiction.

Use the pairs at $(a,b)$ and $(a-1,b-1)$ with $b\ge1$, denoting the latter by $A_-,B_-$. The determinant $A B_- - A_- B$ has degree at most $a+b-1$ and order exactly $a+b-1$ at zero by the preceding paragraph and $B(0)\ne0$. It cannot vanish at $ez\ne0$.

## 3. Which sign to use

In $K=\mathbb Q(\alpha)$ take absolute values with ordinary absolute value at each real embedding and $|x|_{\mathfrak q}=(N\mathfrak q)^{-v_{\mathfrak q}(x)}$ at finite primes. Their product on nonzero elements is one. At places where $|\beta/\alpha|_v<1$ put $w_v=-\log|\beta/\alpha|_v$. Their sum $W$ is also the sum of $\log|\beta/\alpha|_v$ at places where this is positive.

* For integral roots the finite weights are $v_q(\beta)\log q$ at $q\mid\beta$, and $W=\log\alpha$.
* For irrational roots, $(\alpha)$ and $(\beta)$ are coprime since a common prime would be above a divisor of $P,Q$. At the primes of $(\beta)$ the finite weights are $v_{\mathfrak q}(\beta)\log N\mathfrak q$ and sum to $\log|Q|$. The other real embedding exchanges the roots. Thus $W=2\log\alpha$.

In the irrational case each rational prime of $Q$ has exactly one prime above it dividing $(\beta)$. Indeed if it split and both primes divided $(\beta)$, both would divide $(\alpha)$ by conjugation as well. Thus in either case a subset of the small places has weight $\log u$ or $W-\log u$, where $u$ is a unitary divisor of $|\beta|$ or $|Q|$ as appropriate. The table excludes every subset weight in $[W/4,3W/4]$.

At each small place and large $p$ the power series
$$
 f_p(X)=g(X)(1-X^p)^{1/2}
$$
converges at $X=ez$ with value $\pm y$. Consequently for one sign $\sigma$, the places where $f_p(ez)=\sigma y$ have total weight at least $(3/4+\epsilon)W$ for a fixed $\epsilon>0$. This margin is independent of $p$ because there are finitely many subsets.

## 4. The contradiction

Choose $b=\lfloor(p-1)/4\rfloor$, $a=h+b$. Then $s=a+b+1\le p$, $s=p+O(1)$ and $a=3p/4+O(1)$. Both pairs of §2 give order at least $s-2$ for $A-B f_p$ because $f_p-g=O(X^p)$. At the matching small places,
$$
 \log|A(ez)-\sigma yB(ez)|_v\le -(s-2)p w_v+O(p\log p)
$$
when the expression is nonzero. Indeed at a real place the binomial series for both factors have coefficients bounded by one, so the tail is bounded geometrically with the coefficient bound of §2. At a finite small place $4^j[X^j]f_p$ is integral by the binomial formulas. Its tail after multiplication by $B$ is bounded by $|4|_v^{-(s-2)} |z|_v^{s-2}$ once $|z|_v<|4|_v$.

At every place $y^2=\sum_{j=0}^{p-1}(ez)^j$ gives $|y|_v\le\max(1,|z|_v)^h$ with an extra $\sqrt p$ allowed at real places. Hence all other places together contribute at most $apW+O(p\log p)$ to the logarithmic product, since $\deg B+h\le a$ and at finite places the polynomials have integral coefficients. If the expression were nonzero, the product formula would give
$$
 0\le pW\big(a-(s-2)(3/4+\epsilon)\big)+O(p\log p)<0
$$
for large $p$. Thus both pairs must vanish, contradicting the determinant in §2.

Finally for $p$ large the only possible odd index prime $p$ in $C_n$ would have reduced root ratio of order one or two, requiring $p\mid P\Delta$. At two the ratio, when defined, has order one or three and cannot have order $p^2$. These order tests follow by reducing the [cyclotomic polynomial](return-rank.md). Every prime in $C_n$ then first appears at $n$ outside the discriminant with its valuation unchanged. Nonsquareness gives the required witness.

This result concerns real roots. It leaves the intermediate divisor case unresolved and makes no claim of priority or formal verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.

Run `python3 -B audit_square_index.py`. The [diagnostic](audit_square_index.py) checks the orders, cleared denominators and nonzero monomial determinants for 202 adjacent pairs by exact arithmetic. It does not test the asymptotic conclusion.
