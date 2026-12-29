# Exact Padé orders for square roots with odd linear coefficient

See the [Lean proof by Pascal matrices](normal-lean.md) for a second argument for §§1–2, including rational powers and a smaller sufficient denominator.

**Proof draft for review.** For instance
$$
 \sqrt{1+X+\cdots+X^{p-1}}=(1-X)^{-1/2}+O(X^p).
$$
Our [first approximation](square-index.md) used just this initial stretch. Can one prescribe an order much larger than $p$ and still know that two approximations are independent? The answer below is yes. All higher terms of the polynomial leave the **2-adic valuation** of the leading determinant unchanged.

Let $F\in\mathbb Z[[X]]$ have $F(0)=1$ and odd linear coefficient $c$. Write $f=\sqrt F=\sum f_j X^j$ with $f_0=1$ and $f_j=0$ for $j<0$. For $k\ge1$ and $s\ge0$ we claim
$$
 v_2\det(f_{s+i-j})_{0\le i,j<k}
 =-ks-\sum_{i=0}^{k-1}v_2\left(\frac{(s+i)!}{i!}\right). \tag{1}
$$
Here $v_2(2)=1$. In particular no such determinant vanishes. The oddness matters. For $F=1+X^2$ the determinant at $k=s=1$ is zero.

![Only the consecutive final rows attain the smallest 2-adic valuation.](normal.svg)

## 1. The determinant

Factor $f=g e$ where $g=(1+cX)^{1/2}$ and $e=(F/(1+cX))^{1/2}$. The series inside the second square root has integral coefficients and no linear term. Thus
$$
 v_2(e_j)>-j\quad(j>0),\qquad e_0=1.
$$
Indeed a term of positive degree $j$ can only use binomial coefficients $\binom{1/2}{r}$ with $1\le r\le j/2$, of valuation $-r-v_2(r!)>-2r$. An absent term has infinite valuation.

For increasing nonnegative row indices $l_0,\ldots,l_{k-1}$ consider $D(l)=\det(g_{l_i-j})_{0\le i,j<k}$. With $\delta_i=i$ and $V(l)=\prod_{i<j}(l_j-l_i)$,
$$
 v_2 D(l)=
 -\sum_i (l_i-i)-\sum_i v_2(l_i!/i!)
 +v_2\big(V(l)/V(\delta)\big). \tag{2}
$$
Remove the odd factors $(-c)^{l_i-j}$ by row and column scalings, leaving the coefficients $a_m=(u)_m/m!$ with $u=-1/2$ and rising factorial notation. Set $a_m=0$ for negative $m$. Dividing row $l$ by $a_l$ and multiplying it by $(u+l-k+1)_{k-1}$ gives column $j$ the entry
$$
 l(l-1)\cdots(l-j+1)\,(u+l-k+1)_{k-1-j}.
$$
This works also for $l<j$ because the falling product vanishes. Each column is polynomial in $l$ of degree at most $k-1$. The evaluation determinant is a constant times $V(l)$ by change of basis from monomials. Determine the nonzero constant by comparison to $l=\delta$, where the original determinant is one. The rising row multiplier always has valuation $-(k-1)$ and $v_2(a_l)=-l-v_2(l!)$. This proves (2). The last ratio in (2) is an integer since it equals $\det\binom{l_i}{j}$, again by the leading coefficients.

Now multiply the lower triangular coefficient matrices for $e,g$, truncated at row and column $s+k-1$. In the Cauchy–Binet expansion for (1) select intermediate indices $l_0<\cdots<l_{k-1}$. Necessarily $i\le l_i\le s+i$. Put $J=\sum_i(s+i-l_i)$. Relative to the last possible rows $l_i=s+i$, (2) gives a gain of at least $J$ in valuation since every $l_i!$ divides $(s+i)!$ and the consecutive Vandermonde ratio is one. Meanwhile any nonzero product in the complementary determinant $\det(e_{s+i-l_j})$ has total index $J$ and valuation strictly above $-J$ if $J>0$. Thus only the final set of rows has minimum valuation. There the complementary determinant is one. This proves (1).

## 2. Adjacent approximations

For nonnegative integers $a,b$, solve
$$
 \deg A\le a,\qquad \deg B\le b,\qquad A-Bf=O(X^{a+b+1}).
$$
Take the signed maximal minors of the $b$ rows with indices $a+1,\ldots,a+b$ and columns $j=0,\ldots,b$, entry $f_{i-j}$, as the coefficients of $B$. An empty determinant is one. Truncate $Bf$ through degree $a$ to obtain $A$. Then $B(0)\ne0$ by (1) with $k=b,s=a$ when $b>0$. The first omitted coefficient at $a+b+1$ is nonzero since adjoining that row gives (1) with $k=b+1,s=a+1$. Thus the order is exact.

For $a,b\ge1$ use also the pair $L,D$ at $(a-1,b-1)$. Then
$$
 AD-LB=\text{nonzero constant}\cdot X^{a+b-1}.
$$
Indeed the order is exactly $a+b-1$ by subtracting the two errors after cross multiplication, and the degree is at most that large. Consequently for any $z\ne0$ and any $y$, at least one of $A(z)-yB(z)$ and $L(z)-yD(z)$ is nonzero.

Since $4^j f_j$ is integral for $j\ge0$, multiplying both polynomials of the first pair by $4^{ab+a+b}$ suffices for integrality. In each minor product the sum of entry indices equals the sum of row numbers minus the sum of the selected columns, at most $ab+b$. Convolution through $a$ adds at most $a$. The same bound works for the second pair.

## 3. Application to heights

Let $F=\Phi_m$ with $m>2$ squarefree and $d=\varphi(m)\to\infty$. Its linear coefficient is $-\mu(m)=\pm1$. Let $z\ne0$ lie in a number field $K$, with absolute logarithmic height $H>0$ in bits. Use [the height conventions](height-gap.md) there. Assume every subset of places with $|z|_v<1$ has weight differing from $H/2$ by at least $\eta H$ for fixed $0<\eta\le1/2$. If $F(z)$ is square in $K$, then
$$
 \frac Hd\le \frac{1}{1-\sqrt{1-4\eta^2}}+o(1). \tag{3}
$$
In particular, $H\eta^2/d>1/2$ with a fixed margin suffices to exclude squares for large $d$. There is no restriction on the degree of $K$.

First $\log_2\sup_{|X|\le1}|F(X)|=o(d)$. On the circle of radius $1-1/m$ each factor $1-X^j$ in the Möbius product has modulus between $1/m$ and 2. Cauchy's estimate bounds every coefficient by $m^{\tau(m)}(1-1/m)^{-d}$. This suffices since $\tau(m)=m^{o(1)}$ and $m/d\le\tau(m)$. Thus $f$ is analytic on the open disk and bounded by $2^{o(d)}$, as are all its Taylor coefficients.

Choose $a-b=d/2$ and $S=a+b=u d+O(1)$ with fixed $u>1/2$. The unscaled minors in §2 have absolute values at most $b!2^{b\,o(d)}=2^{o(d^2)}$. The truncation and the second pair obey the same bound. After scaling to integers all coefficients thus cost at most $2ab+o(d^2)$ bits.

Suppose $y^2=F(z)$. At each small infinite place and finite place with $|z|_v<|4|_v$, assign the sign giving $f(z)=\pm y$. At other small places assign signs arbitrarily. Choose a sign $\sigma$ matching weight at least $(1/2+\eta)H$ and choose the nonzero expression from §2 at $\sigma y$. The product formula gives
$$
 H\big((S-1)(1/2+\eta)-a\big)\le 2ab+o(d^2). \tag{4}
$$
Indeed $|y|_v\le\max(1,|z|_v)^{d/2}$ at finite places. The same bound with a factor $2^{o(d)}$ holds in ordinary modulus at infinite embeddings, using reciprocity outside the disk. Thus the basic growth exponent is $a=b+d/2$. At matching finite places the Taylor tail gains $(|z|_v/|4|_v)^{S-1}$, valid even where the sign assignment was arbitrary since there this is at least one. The denominator costs at most $2(S-1)$ bits. At matching infinite embeddings Schwarz's lemma of order $S-1$ on the open unit disk gains $|z|^{S-1}$ for the bounded error function. The archimedean coefficient cost is counted once after division by the field degree.

For $u\eta>1/4$ we obtain
$$
 H/d\le\frac{u^2-1/4}{2(u\eta-1/4)}+o(1).
$$
For $\eta<1/2$ take $u=\eta/(1-\sqrt{1-4\eta^2})$. At $\eta=1/2$ let $u$ decrease to $1/2$ after taking the limit superior. This proves (3).

For applications, [using both ends](reciprocal.md) gives an alternative inequality and a worked Lucas example. An extra nonsquare factor such as a [returning prime](complex-pade.md) is still outside this argument.

Run `python3 -B audit_normal.py` for the [exact checks](audit_normal.py). This is a proof draft without a claim of priority or end-to-end formal verification. Ian Doxsee used Astra 6.3 extensively. Independent review is pending.
