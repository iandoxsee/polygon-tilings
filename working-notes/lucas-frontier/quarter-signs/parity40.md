# Testing odd multiplicities directly

**Research draft.** The rule for every index above 30 remains open. [The audit](audit40.md) explains why applying a stronger first-order bound to every even exponent fails at exponent two. Here we take a square root **before** estimating the first-order term. The predicted gain survives even when every new prime occurs exactly twice. The price includes old primes, which still obstruct the method at composite indices. See the [counts and limits](#what-remains) below.

There are two independent spectral inputs. [The degree-30 argument](cover40.md) and [the resulting tail](arch40.md) concern simple primitive factors. The degree-eight argument here uses OpenAI's [Absolute spectral height inequalities, Corollary 3.5](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) and local estimates as in [EMW, §§2 and 15](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf). Dihedral covers in this setting have prior art, in particular Pham's [Free Fibres](https://www.semanticscholar.org/paper/26223c13181d5df7c76db7d9299e7428102c3fcb). No priority claim is made. The application of these spectral results needs further scrutiny. [Lean](Parity40.lean) verifies parts of the reduction only.

## The parity estimate

Use [the usual recurrence and admissibility](scale39.md). Let $\alpha,\beta$ be the roots, $a=\alpha/\beta$, $D=P^2-4Q$ and $h=h(a)=\log\max(|\alpha|,|\beta|)\ge1/3$. In this section suppose $D<0$, so $|a|=1$ and $h=(\log Q)/2$. Take any squarefree $m\mid n$, $k=n/m\ge31$, $X=a^k/\zeta_m$ with a primitive root of unity, and $H=h(X)=kh$. Work over a common Galois field containing the quantities below. At each finite place $v$ over $p$ use $V(p)=1$, $\nu=V\log p$, $n_v=[E_v:\mathbb Q_p]/[E:\mathbb Q]$. Define
$$ J=\sum_{\substack{v\mid p,\ p\nmid 2mQD\\V(1-X)\ {\rm odd}}}n_v\log p . $$
The valuation in this definition is integral. We propose the inequalities
$$
 0.052 H < J/2+\log m+
 \begin{cases}1.5h+5.6 &m=1,\\ h+5.2&m>1.\end{cases}             \tag{1}
$$

### The point and its height

Choose $r^2=1-X$, $w=(r-1)/(r+1)$, $z^4=w$. Then $X=-4w/(1-w)^2$. Use the two marks
$$ M_s=[s+1:i(s-1)],\qquad s=z,iz. $$
Neither is rational. A real ratio of the coordinates forces $|s|=1$, which makes $X$ real, impossible for a nontorsion point on the unit circle.

For the Euclidean height at infinity and max norm elsewhere,
$$ 2h_2(M_s)\le H/4+1.14 . $$
Compare the displayed representatives with $[-4w:(1-w)^2]$. At infinity write $t=|s|$. Since $|1-w|^2=4|w|$, we have $|t^2-t^{-2}|\le2$ and $t^2+t^{-2}\le2\sqrt2$. Twice the log norm of the mark minus a quarter of the log norm of the latter representative is
$\log(\sqrt2(t+t^{-1}))\le\frac12\log(4+4\sqrt2)<1.14$.
At odd primes the difference is zero by unimodularity and $s^4=w$. The same holds at 2 if $s$ is a nonunit. For a dyadic unit write $j=V(s-1)$. We need $2\min(j,1)\ge\frac14\min(2,2V(1-w))$. This is immediate for $j\ge1/4$. Otherwise each fourth root of unity differs from $s$ at depth $j$, so $V(1-w)=4j$.

### Spectral comparison

For each mark take integral unimodular flag bases with projective coordinate $t_v$ integral. Use $T=9/4$ and the identity metric. For lower bounds $c\le\nu(t_v)$, $d\le\nu(\partial t_v)$ with $c\ge0$, $d\le c$, and flag height $S$, Corollary 3.5 uses
$$ b_v=\frac1{1-1/T}\max_{u\ge0}
 \left(\int_1^T\min(u,d/x,2c/x-u)\,\frac{dx}{x}-Su\right). $$
The weighted sum is at most $2h_2(M_s)+K_+(T)$, with $K_+(T)<-0.84$ from (3.11). The [rational checks](audit-parity40.py) include this evaluation. The expression is 1-Lipschitz in $d$ since the integral of $dx/x^2$ cancels the normalization. At inactive places use $c=0$, $d\le0$, $S=0$ as permitted there, giving $b_v=d$.

At the poles below take $\lambda=0.935$ and first evaluate at $d=\lambda c$. One flag has $S=0$, the other $S=\frac12\log2$. For both $S<\log(T\lambda/(2-\lambda))$. Substituting the middle optimizer $u=c\sqrt{\lambda(2-\lambda)/T}\exp(-S/2)$ of §3.4 gives
$$ b_v/c=\frac{2\sqrt{T\lambda(2-\lambda)}\exp(-S/2)-2}{T-1}. $$
Their average exceeds $0.604$.

### Local verification

Work in the small local field of the entries with ramification index $e$, even when the ambient Galois extension has much larger ramification. As detailed in [the independent audit](audit40.md), an integral coordinate has
$$ V(\partial t_v)\ge V(t_v)-1-v_p(e),\qquad
 V(\partial t_v)\ge -V(\mathfrak D) $$
with $\mathfrak D$ the local different. Use the latter at inactive places. The audit used $k\ge128$ and different parameters for the active comparison. Here the lower limit is 31.

* For $p\nmid2mQD$ the field of $X$ is unramified. Even valuation of $1-X$ permits removal of a square of a uniformizer, followed by an unramified square root of a unit. Odd valuation costs at most tame quadratic ramification. Both $r\pm1$ are units, so adjoining $z$ adds no ramification. These places cost at most $J/2$ altogether.
* Odd primes dividing $m$ away from $Q$ cost at most $\log m$ in total. The cyclotomic ramification is tame and the other generators come from quadratic steps. At odd $p\mid D$ outside $mQ$, $e\le4$ since $a$ is quadratic and $w$ a unit. For $m>1$, reduction gives $a=1$ and $\zeta_m\ne1$, so $r$ is a unit and $e\le2$. Thus the discriminant costs at most $\frac34\log|D|$ or $\frac12\log|D|$ respectively.
* At 2 the cyclotomic part from $m$ is unramified and the generators $a,i,r,z$ use at most five quadratic steps. Hence $e\mid32$ and every inactive cost is at most $6\log2$.
* At $p\mid Q$ put $q=v_p(Q)$. Hensel gives both original roots locally rational, with $V(a)=\pm q$, each sign of total weight $1/2$. For $V(X)=kq$ one of $z,z^{-1}$ has valuation $kq/4-V(2)/2$ by the equation for $X$. At odd primes its first-order coefficient is integral, and the mark has an integral chart with unit denominator and unramified coefficients. At 2 use the inactive bound.
* For $V(X)=-kq$ we have $V(w-1)=kq/2+V(2)>2V(4)$. Hensel at 1 gives a fourth root in the field of $r,\zeta_m$ over $\mathbb Q_p$. Adjoining $i$ suffices for the others. The ramification is tame at odd primes and $e\mid4$ at 2. Each $s$ is close to a fourth root $t$ with $V(s-t)=kq/2-V(2)$. Take the flag $M_t$. For $t=\pm1$ it is a coordinate axis and taking the ratio costs $V(2)$. For $t=\pm i$ it is a diagonal and the factor $1\pm i$ in the determinant cancels the denominator loss. Both primitive flag vectors admit integral unimodular completions. Rotation exchanges the two types. Thus $c=(kq/2-2V(2))\log p$ works for both. At odd primes $c/\log p\ge15.5$ and $1/15.5<0.065$, so $d=\lambda c$ works. At 2 use $d=\lambda c-3\log2$. The Lipschitz bound and contact loss together cost at most $(3+2\cdot0.604)\log2$ relative to gain $0.604(kq/2)\log p$.

The dyadic allowance $6\log2$ covers either orientation by averaging. The sum of the pole depths before losses is $k\log Q/4=H/2$. Thus the average $G$ of the two spectral sums satisfies
$$ 0.604 H/2-6\log2-\delta\log|D|-\log m-J/2\le G\le H/4+1.14-0.84 $$
where $\delta=3/4$ for $m=1$ and $1/2$ otherwise. Now $|D|\le4Q$ yields (1).

### What remains of the odd support under failure

A prime counted in $J$ has residue order $R$ of $a$ with $R/\gcd(R,k)=m$. If $R=n$ then $V(1-X)=v_p(U_n)$ by $X^m=a^n$ and the good-prime conditions. Under failure of the odd rule this is even. Otherwise some prime $q\mid k$ outside $m$ has $R\mid n/q$. Then $a^{k/q}/\zeta_m^{q^{-1}\bmod m}$ reduces to 1, since its numerator and denominator are $m$-th roots with the same $q$-th power in the residue field. The product formula gives
$$ J\le\sum_{q\mid k,\ q\nmid m,\ q\ {\rm prime}}(kh/q+\log2).       \tag{2} $$
There is no lifting fee even if $p=q$ because only support is being counted. For prime $n$ and $m=1$ actually $J=0$ under failure, since $R=1$ would require $p\mid D$.

## Descent without changing the index

Let $t=3$ or $5$ with $t\nmid n$. If $a=b^t$ in $\mathbb Q(a)$, then $b$ is rational or has conjugate $1/b$. Indeed in the quadratic case the rational norm has odd power 1. Write $u=b+1/b+2=M/N$ in lowest terms with $M>0$ and $N$ signed. We have
$$
 P^2/Q=a+1/a+2=u f_t(u)^2,\qquad f_3(u)=u-3,\quad f_5(u)=u^2-5u+5 .
$$
The denominator on the right is exactly $N^t$ because $f_t$ is integral monic. Hence $N^t=Q$ and $M$ is a square. The pair $(\pm\sqrt M,N)$ has ratio $b$ or its inverse, is coprime and admissible, and its height is $h/t$. The sum of the $t$-th powers of its two roots has square $P^2$, so choose the sign to get $P$.

[**sameIndex**](Parity40.lean) proves directly in the recurrence that a witness at $n$ for the smaller pair remains one at $n$ for the powered pair. Its rank is preserved by coprimality and its valuation by $p\ge n-1>t$. Thus failure descends. Iteration terminates since height is bounded below. Conjugation type is preserved. This descent is for odd witnesses only in the calculation below.

For the degree-30 comparison, descend by fifth powers whenever $5\nmid n$. Then for every $m$ the $d=1$ case applies by the commuting-automorphism argument in [arch40 §2](arch40.md). If $5\mid n$, restrict that comparison to $5\mid m$ and apply [cover40](cover40.md). The parity comparison may use a different $m$ on the same pair.

## All prime indices from 83 in the draft

For nonreal roots take $m=1$ in (1) at prime index $\ell$. Failure implies $\ell<352$ and
$$ (0.052\ell-1.5)h<5.6 . $$
This bounds height even at 31, where it gives $h<50$. The resulting coefficient box there is impractical.

For real roots first descend by cubes. Now $a^\ell$ cannot have a twelfth root over $\mathbb Q(\zeta_{12},a)$. Otherwise $a$ is a cube there by coprimality, hence in $\mathbb Q(a)$ by the norm in an extension of degree dividing four. Apply the [corrected degree-12 estimate](spectral39.md) with $m=d=1$. Use the local calculation in [cover40](cover40.md) with $r=12$, valid since $\ell\ge31$. Thus $D_0\le\log12+h+1.5\log2$, $e\le96$, $R/Y<4.8$. In the stable case the repeated mass is bounded by
$$ 4.8\big(\ell h/6+h+2.5\log2+\log24+\log12+\log8+\log12-4\cdot0.962\big)
 <0.8\ell h+4.8h+40 . $$
The small-margin estimate in spectral39 is stronger. For real roots $|U_\ell|\ge\exp((\ell-1)h)/2$ by the geometric sum, also when the smaller root has opposite sign. All factors apart from $\ell$ are primitive, and $\ell$ itself occurs at most once by the discriminant calculation in [arch40](arch40.md). Under failure
$$ (\ell-1)h-\log2-\log\ell\le0.8\ell h+4.8h+40 . $$
Thus $\ell<800$ and $(0.2\ell-5.8)h\le41+\log\ell$.

[The exact integer test](audit-parity40.py) checks the resulting boxes from 61 for nonreal roots and 83 for real roots. It selects $A$ with certified $\log A$ above the height bound, uses $P>0$ by symmetry, $P<2A$, $|Q|<A^2$, $Q>PA-A^2$ and the appropriate sign of $D$. The primitive part $|U_\ell|/\gcd(U_\ell,\ell)$ was never square in 28,720 and 193,548 evaluations respectively. This prime-index argument does not depend on the degree-30 estimate.

## What remains

[The uniform draft tail](arch40.md) starts at 1,500,000. The [Lean minimal-index reduction](MinimalIndices.lean) together with [power descent](PowerDescent.lean) then leaves squarefree indices below this plus 28 repeated bases. The table partitions the 911,872 squarefree indices from 31 through 1,499,999. Each successful row claims all admissible coefficients under the paper inputs. Counts depend on the order of the tests.

| First sufficient argument or remaining obligation | Indices |
|---|---:|
| Prime argument from 83 | 114,133 |
| Degree 30 with the low-height check where needed | 775,627 |
| Degree eight needed for at least one nonreal height range | 20,956 |
| Open for nonreal roots only | 687 |
| Left open for both types by this scan | 469 |

There are [1,156 squarefree obligations](residual40.csv), plus the 28 repeated bases, without relying on older small-index drafts. The largest listed base is 230,230. This maximum alone is **not** a cutoff for all indices, since powers of outstanding bases still require attention below the uniform tail. Taking the [earlier census through 1,000](index-census.md) as an additional paper input leaves **840** squarefree indices, 645 for nonreal roots only and 195 left for both. No row represents a known failure. The list is conservative, e.g. a row left for both types may have a separate proof for one. The finite list of indices does not imply finitely many coefficient pairs remain.

### Reproducing the scan

[frontier40.py](frontier40.py) uses integer arithmetic and upward-rounded logs. Write $W=2^{\omega(n)-1}$, $L=\log n$, $B=n/\gcd(n,2)$. For each selected $m$, the degree-30 comparison is
$$
 [\varphi(n)-\varphi(m)(0.6761k+10.15)]h >
 \varphi(m)(110+20.3\log m)+\text{loss}.
$$
Use $k\ge30$. The losses follow from [arch40 §1](arch40.md) before replacing $1/h$ by 3.

* For real roots use $W(2h+2.1)+L$.
* For nonreal roots below $h=4$ use $WL+36$ by the angular certificates.
* For nonreal roots at $h\ge4$ use $WL+1.4+179h(\tfrac12\log B+1.18)^2$. The use of $B$ follows [angle33](angle33.md) by choosing the nearest integer for even $n$, nearest even integer for odd $n$.

For each nonreal range separately one may instead contradict (1) using (2) and $\log2<0.7$. All comparisons are linear in $h$ with a positive constant cost. Strict success at the lower endpoint suffices. The scan uses selected initial products for $m$ and tests each range from heights 3 and 4. It repeats the low-range comparison from $1/3$ to avoid unnecessary finite checks.

[small40.cpp](small40.cpp) covers heights below 3 at the [3,566 indicated indices](low40.txt), including the real side of the nonreal-only rows. Indeed $\exp(3)<20.086$, $\exp(6)<404$, so $0<P\le40$, $|Q|\le403$ and $Q>21P-441$ by evaluating the quadratic at 21. The code retains a superset. At squarefree $n$ the product of $U_j$ over $j\mid n$ equals the homogeneous cyclotomic value times a rational square by Möbius inversion. By the old-prime calculation in arch40 and the [candidate criterion](exception-audit.md), failure requires this product to be a signed square or a signed square times a prime $r\mid n$ with $n/r\le r+1$. There is at most one such $r$. At an auxiliary prime $l\equiv1\bmod4$ both signs have the same quadratic character. A negative character rules out the indicated class. The code checks $U_b=0$ and $U_{b+1}\ne0$ modulo $l$ for $b=l-(D/l)$ and uses $U_{jb+s}=U_{b+1}^j U_s$ there by the recurrence. All 38,455,744 tests passed, using primes at most 373.

~~~sh
python3 audit-cover40.py
python3 audit-arch40.py --angles
python3 audit-parity40.py
python3 frontier40.py
g++ -O3 -std=c++17 small40.cpp -o /tmp/small40
/tmp/small40
python3 audit-frontier40.py
~~~

The [separate comparison](audit-frontier40.py) regenerates the supports by a different sieve and checks successes with unrounded floating-point formulas as a diagnostic. [Log](parity40-checks.txt). Compile the four Lean modules with the project dependencies including Audit27, and run leanchecker on each output. The kernel checks include coefficient transfer, trace identities, chart identities, gains, the numerical implications and the [independent audit lemmas](audit40.md). The local ramification and spectral applications, analytic estimates, sieve and end-to-end conclusion remain outside those proofs.

The chief obstruction to (1) is quantitative. After substitution of (2) the coefficient of $kh$ can drop from $0.052$ to $0.052-\tfrac12\sum_{q\mid k,\,q\nmid m}1/q$. Moving more primes into $m$ reduces this loss but shrinks $k$ and increases the fixed fee. A way to remove the old factors before the quadratic lift while retaining the poles at $Q$ would address this obstruction uniformly.
