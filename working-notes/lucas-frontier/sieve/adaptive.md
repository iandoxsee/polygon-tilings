# Even a growing family of shifts can miss the obstruction

**Proposed limitation theorem for review.** Use the [squarefree projection](shifts.md#1-project-to-a-single-prime) at the largest prime $q$ of $N=hq$. Fix a nonempty finite set $\mathcal F$ of nonzero rational numbers. There exist an odd squarefree $h>1$, a constant $\rho>0$ and arbitrarily large primes $q=ch-1$ with $c\equiv2\bmod4$ such that **one common cutoff for each $q$ passes all tests**
$$
 r h^j\pmod q,\qquad r\in\mathcal F,\quad j\in\mathbb Z,\quad |j|\le\rho\log q.
$$
One may include $1$ in the finite list to test the shift by $h$, which tests the unscaled positions in the projection. The same cutoff passes at least $\exp(\rho\log q/\log\log q)$ distinct multipliers from the larger family below. The constants may depend on the finite list. As in [the fixed-list construction](variable-obstruction.md), the cutoff can be realized by coprime Lucas coefficients with $Q\equiv2\bmod4$, $P^2<4Q$, the prescribed returning prime of odd valuation in the cyclotomic factor and the adjacent-exponent interval constraint, at either $N$ or $2N$.

These are examples for specific projected equations. They do not rule out other adaptive tests, and they do not give Lucas sequences without witnesses. The extra divisor sign constraints of [the discriminant argument](sqfree.md#3-testing-more-integers) are not imposed here.

![Taking shifts by a divisor and its inverse covers powers on both sides of zero](adaptive.svg)

## 1. Two families of shifts

The idea is to make a shift change the step of each prefix while leaving all inputs to the floor-sum calculation unchanged. Only the common height needs additional control. Two elementary congruence conditions suffice to match the heights for every divisor of an auxiliary integer.

Choose $L$ divisible by 4 so that the test list of [the fixed-list argument](variable-obstruction.md) includes the absolute values of $r$ and $r/2$ for $r\in\mathcal F$, allowing the identity. Thus each reduced positive fraction $a/b$ has $ab\mid L$. Put $R=2L$ and let $T$ be the number of tests in the full list for $L$. Construct $h$ as in §1 there, with $2^{\omega(h)}-2\ge T$. In particular all its prime factors are $1\bmod 8LR$ and its successive divisors are well separated.

Take any positive integer $C$ all of whose prime factors are $1\bmod R$. Choose an arbitrarily large prime
$$
 q=2CDh-1>2RLC^2h,\qquad D\equiv1\pmod R.
$$
This is possible by Dirichlet's theorem since $2Ch-1$ is coprime to $2ChR$. Set $c=2CD$. We will pass the full list for $L$ multiplied by any shift
$$
 g=1/s\quad\text{or}\quad g=2hs,\qquad s\mid C.
$$
All shifts are interpreted modulo $q$. Here $C$ need not be prime to $h$.

The target at $gr$ equals that at $r$ for every listed fraction $r=a/b$. Indeed $g^{-1}$ is represented by $u=s$ or $u=CD/s$, respectively. Every divisor $s$ is $1\bmod R$, so $u\equiv1\bmod R$. Also $2bu<q$ since $b\le L$ and $h>L+1$. Thus the inverse bit at $gr$ is
$$
 [2(-buq^{-1}\bmod a)\ge a],
$$
unchanged from $r$. Both shifts are squares modulo $q$. In fact $q\equiv1\bmod8$, and for each prime $p\mid hC$ reciprocity gives $(p/q)=(q/p)=(-1/p)=1$. Negation adds the $-1$ bit on both sides, covering negative multipliers too.

## 2. The common cutoff

Use the construction of [the fixed-list obstruction](variable-obstruction.md), including
$$
 X=\frac{k}{hq},\qquad qX=AR+1+z,\qquad
 z=\left(\frac12-\frac{3}{8L}\right)(1-1/h).
$$
We make two changes.

* Reserve the last cell $x_h=L-1$ in addition to $x_1=L/2-1$, where $x_d=\lfloor LdX\rfloor\bmod LR$. In the last cell require $hX=BR+1-\eta$ with $0<\eta<1/(2LC)$. This uses an open subinterval of width $1/(2LCh)$ inside the chosen last cell. All intermediate cells can still be prescribed independently by the nesting argument.
* Require $AR+2\equiv0\bmod C$. This is a single progression for $A$, since $(C,R)=1$. The permissible values of $X$ have spacing $RC/q<1/(2LCh)$ and therefore meet the last subinterval.

As before $k$ is integral, $J_d=\lfloor qdX\rfloor\equiv1\bmod R$ and $(q+1)X=AR+2-\epsilon$ with $0<\epsilon<1/L$. The original vector can still be prescribed arbitrarily. In the notation of the fixed-list proof the offset is now $V(L/2-1)+V(L-1)$ since the number of unreserved cells is even. The remaining $2^{\omega(h)}-2$ cells suffice to choose any sum of at most $T$ basis vectors. Choose the target on the original list.

## 3. Why the shifted equations agree

At divisor $d\mid h$, the original term uses the unmodified step $t=ch/d$ with $q=td-1$. The shifted numerator floor for $gr$ has step $t'$ with the following factorization.
$$
 \begin{array}{c|cc}
 g&t'&d'\\\hline
 1/s&ch/(sd)&sd\\
 2hs&2sh/d&CDd/s
 \end{array}
$$
Indeed $t'\equiv tg\bmod q$ and $q=t'd'-1$ in both rows. We retain the original endpoint $qdX$, not $qd'X$. Equivalently use the [shared-height formula](variable.md) at the real endpoint with $X'=dX/d'$. That calculation only needs the factorization, the endpoint and the sign. In particular it does not require $d'$ to divide $h$.

We have $t'\equiv2$ and $d'\equiv1\bmod R$. The two endpoint records $J_d,x_d$ are unchanged. The new height $\lfloor Lt'dX\rfloor$ is $2L-1\bmod LR$ in either row, as follows from
$$
 t'dX=\frac{AR+2}{s}-\frac{\epsilon}{s}
 \quad\text{or}\quad
 t'dX=2s(BR+1)-2s\eta .
$$
The first displayed integer part before subtracting the error is integral because $s\mid C\mid AR+2$. Both main terms are $2\bmod R$, and both errors are strictly between zero and $1/L$.

Consequently each numerator floor sum has the original parity. The subtracted floor remains the original one since the tested multiplier is $gr$ itself. The $1/1$ case therefore covers the shift alone, and negation also works since the number of positions away from multiples of $q$ is unchanged. This verifies all tests at once.

The interval inequalities are unchanged, so the argument of [§§3–4 of the fixed-list construction](variable-obstruction.md#3-realizing-the-target) supplies the promised coefficients. No claim about valuation parity at all other primes is needed.

## 4. Size of the families

The preceding three sections need no quantitative theorem on primes in progressions. For the growth rates we use Linnik’s theorem on the least prime in a reduced arithmetic progression, in the form stated in §5. See Yu. V. Linnik, “On the least prime in an arithmetic progression,” I and II (1944). Let $M$ tend to infinity and set
$$
 C=h^M\prod_{i\le M/\log M}\ell_i,
$$
where $\ell_i$ are the successive primes $1\bmod R$ not dividing $h$. The prime number theorem in this fixed progression gives $\log C=O_{h,L}(M)$. Put $D_0=RLC+1$ and choose the least $v$ with $R^v>D_0$. The progression
$$
 q\equiv 2ChD_0-1\pmod{2ChR^v}
$$
is reduced, and its least positive representative already exceeds $2RLC^2h$. Every positive member has the required form. Linnik's theorem supplies a prime with $\log q=O_{h,L}(M)$ since $R^v\le RD_0$. Also $\log q\gg M$ by the lower bound.

Take $s=h^i$ for $0\le i\le M$. The first row gives $rh^{-i}$ and the second, applied to $r/2$, gives $rh^{i+1}$. This proves the powers assertion. Finally $C$ has at least $2^{\lfloor M/\log M\rfloor}$ divisors. The shifts $1/s$ are distinct modulo $q$ since $C<q$, proving the second growth assertion after decreasing $\rho$ if needed.

## 5. Allowing the rational list itself to grow

There is also an **absolute** $\alpha>0$ and an unbounded sequence of examples, now with $h$ varying, passing every test
$$
 \frac{a}{b}h^j,\qquad 1\le |a|,b\le(\log q)^\alpha,\qquad |j|\le(\log q)^\alpha .
$$
Here $a,b,j$ are integers. Thus allowing the rational height and the number of powers to grow slowly with the input still does not guarantee success.

To see this take a large integer $Y$, put $L=4\operatorname{lcm}(1,\ldots,2Y)$ and use only the coordinates for $-1$, $a/b$ and $a/(2b)$ with $1\le a,b\le Y$. Reduce fractions, remove duplicates and omit the identity. Each reduced numerator and denominator divides $L$, hence their product does too. There are at most $2Y^2+1$ coordinates. Projecting the full spanning family of §2 to these coordinates still gives a spanning family. Therefore it suffices to use $r=\lceil\log_2(2Y^2+3)\rceil$ prime factors of $h$. The prescription in §2 now matches only the selected coordinates, which is all that is needed.

Write $A$ for an absolute Linnik exponent, so that the least prime in any reduced progression of modulus $m$ is $O(m^A)$. With $m_0=8LR$, build $h$ one prime at a time. Given the product $h_i$ of the first $i$ primes, starting with $h_0=1$, take the least positive $u$ with $m_0^u>8(LR+1)h_i$. Choose the least prime congruent to $1+m_0^u$ modulo $m_0^{u+1}$. It has the required spacing and congruence, and
$$
 \log h_{i+1}\le (1+A)\log h_i+O(\log L).
$$
Since $\log L=O(Y)$ by the Chebyshev bound, this gives $\log h=O(Y^{1+2\log_2(1+A)})$. Take $C=h^Y$ and choose $q$ by the same progression as in §4. Then
$$
 \log q=O(\log C+\log h+\log L)=O(Y^{2+2\log_2(1+A)}).
$$
Every positive $\alpha<1/(2+2\log_2(1+A))$ now works, by taking $s=h^i$ for $0\le i\le Y$ as before. This second construction uses only the least-prime bound and elementary estimates.

## 6. Check

The [script](adaptive.py) tests the construction with $L=4$ and $C=h$. It compares all 80 multipliers with the target by Euclidean floor sums at the original steps, including the prescribed interval inequalities. [Output](adaptive.txt). The large prime is certified as follows. For its printed seed $a$, compute the traces $x^j+x^{-j}$ for a root of $x^2-ax+1$ modulo each prime divisor of $q$. A trace of 2 at $j=q+1$ and a trace different from 2 at $j=(q+1)/p$ for every prime $p\mid q+1$ force exact order $q+1$. At a prime divisor $l$ the order divides $l-1$ or $l+1$, so $l=q$. The factors of $q+1$ are all below $2^{64}$.

~~~sh
python3 -B adaptive.py | diff - adaptive.txt
~~~

Draft for independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
