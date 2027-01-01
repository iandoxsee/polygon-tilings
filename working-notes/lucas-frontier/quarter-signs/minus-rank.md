# A rank bound computed from the index alone

[Direct dyadic test](dyadic-lift.md) · [Seven improved bounds](sparse-welch.md) · [Remaining parity](trace-screen.md) · [Lean](MinusRank.lean) · [Audit](audit-minus.txt)

**Proof draft.** At a prime $p$, a single integer $v(p)$ computed from powers modulo $p$ bounds the narrow binary class rank used in the Lucas arguments. This uses classical class field theory and the relative class number formula. We make no novelty claim for the class group inequality. The application is to get an explicit sufficient inequality in $p,P,Q$ where previously a separate rank estimate and enough auxiliary primes were needed.

## 1. What to check

Use nonzero coprime integers $P,Q$ with $P^2-4Q\ne0$ and nontorsion Lucas root ratio, $p\ge17$ prime, and $n=p$ or $2p$. A witness is a prime away from the discriminant dividing $U_n$ to odd order and no earlier positive term. Write $d=(p-1)/2$, choose a primitive root $g$ modulo $p$, and take $a_i$ the least positive residue of $g^i$. Set
$$
 H(X)=1+a_{d-1}-p+\sum_{i=1}^{d-1}(a_i-a_{i-1})X^i,\qquad
 v(p)=v_2\big(\operatorname{Res}(X^d+1,H)\big).
$$

For example, if $4\mid Q$, put $t=v(p)+2$. By [the direct test, §7](dyadic-lift.md#7-sharper-tests-for-growing-rank), **both indices have witnesses** if
$$
          p-1>12t\left\lfloor\log_2(2(P^2+4|Q|)^t)\right\rfloor .
$$
No test prime, sign condition or class group input remains in this inequality. For odd $Q$ use (1) of the same note with the shorter $L$ of §7. The full coefficient window gives a more theoretical conclusion. With $B=b^{10000}$ from [the effective theorem](effective-granville.md), for $\log p\ge600B$ any failure requires
$$
 v(p)>p^{0.166}\quad (4\mid Q),\qquad v(p)>p^{0.08}\quad (Q\text{ odd}).
$$
This holds at the **individual** prime. There is no proof yet that $v(p)$ is always that small. Large $v(p)$ would only defeat this sufficient test. The earlier universal eventual bound still applies.

## 2. Why the narrow group is controlled

Let $F=\mathbb Q(\zeta_p)$ and $K=F^+$. Denote ordinary ideal class groups by $C_F,C_K$ and the narrow group of $K$ by $C_K^+$. Put $r=\dim_{\mathbb F_2} C_K^+/2C_K^+$. Then
$$
                     2^r\mid h^-(p)=|C_F|/|C_K|.
$$

* Extension $j:C_K\to C_F$ is injective. If an extended ideal is $(\alpha)$, then $\alpha/\bar\alpha$ is a unit of absolute value one at every embedding, hence a root of unity $\pm\zeta_p^i$. Adjusting $\alpha$ by a power of $\zeta_p$ makes it real or purely imaginary. In the second case $\alpha/(\zeta_p-\zeta_p^{-1})$ belongs to $K$, so $\alpha$ has odd valuation above $p$ since the denominator has valuation one. An extended ideal has even valuation there by total ramification. In the first case the generator descends, proving injectivity.
* Norm $C_F\to C_K^+$ is well defined since norms of elements are totally positive. It is onto. The narrow Hilbert class field of $K$ is unramified at finite places, whereas $F/K$ is quadratic and ramifies at $p$. Thus the intersection is $K$. In the compositum, Chebotarev supplies for any specified narrow class a prime ideal of $K$ in that class splitting in $F$. This ideal is the norm of a prime of $F$.
* The norm of an extended ideal is its square. Its narrow class vanishes modulo doubles, independently of which narrow lift represents the original ideal class. Hence $C_F/j C_K$ surjects onto $C_K^+/2C_K^+$, giving divisibility.

[MinusRank.lean](MinusRank.lean) proves the finite group divisibility and rank comparison given the stated map properties and orders. It also checks the combination with the earlier local dimension bound. The number field inputs are external. In the [Lucas reduction](local-dimension.md#2-global-upper-bound) the ratios generate unramified quadratic extensions at finite places only. This is why controlling the **narrow** group matters.

## 3. Computing the order

The classical relative class number formula for prime conductor (see Washington, *Introduction to Cyclotomic Fields*, chapter 4) is
$$
                 h^-(p)=2p\prod_{\chi\ \mathrm{odd}}(-B_{1,\chi}/2).
$$
The unit index is one by the same conjugation argument as above applied to a unit. The characters are parametrized by $\omega=\chi(g)$ with $\omega^d=-1$. Pairing $a$ with $p-a$ gives
$$
 p B_{1,\chi}=G(\omega),\qquad G(X)=\sum_{i=0}^{d-1}(2a_i-p)X^i .
$$
Now $2H$ is the remainder of $(1-X)G$ modulo $X^d+1$. Since $\prod_\omega(1-\omega)=2$,
$$
            |\operatorname{Res}(X^d+1,H)|=p^{d-1}h^-(p).
$$
This proves $r\le v(p)$ without assuming that the circular units realize every sign pattern.

## 4. Numerical implications

In the three examples where the circular signatures had a deficiency, the earlier bound from the [degree of the annihilator](projected-collapse.md#4-three-deficient-fields) on the dimension of the conjugate span was $96,304,256$. The new bounds are $6,8,8$ respectively. The actual ranks could be lower. The [moment argument](sparse-welch.md) uses these numbers, with the very same products of auxiliary primes, to raise the allowed exponents of $|Q|$ from $19,7,7$ to $74,52,10$. It covers the previously omitted correction as well. The [single-unit test](trace-screen.md) independently fills $Q\equiv2\bmod4$ in all seven examples.

Among the 1,223 primes from 17 through 10,000, the largest computed $v$ is 15 at 3067. The next table counts primes where **both** indices are certified by the dyadic inequality alone, for **all** admissible $P,Q$ with $4\mid Q$ and $P^2+4|Q|\le H_0$. The two tests compare §1 and §7 of the same [dyadic proof](dyadic-lift.md), using $t=v+2$ in both. They are not counts of new indices relative to every earlier method.

| $H_0$ | Basic | Sharper | Of which $v>0$ |
|---:|---:|---:|---:|
|17|225|1139|121|
|33|115|1121|111|
|$2^{10}$|0|1057|78|
|$2^{32}$|0|872|18|
|$2^{64}$|0|682|0|
|$2^{100}$|0|504|0|

A finite census cannot supply the needed asymptotic bound. Even the binary nullity alone can underestimate $v$, for example at 239 it gives three while $v=6$.

## 5. Verification

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra minus-scan.cpp -o /tmp/vminus
python3 -B audit-minus.py | /tmp/vminus > /tmp/mclass
python3 -B audit-minus.py /tmp/mclass
python3 -B audit-dyadic-lift.py
python3 -B audit-moment-gap.py
python3 -B audit-absolute.py
~~~

[Polynomial scan](minus-scan.cpp) · [Independent checks](audit-minus.py) · [Results](audit-minus.txt). Use NumPy and SymPy with assertions enabled.

The scan computes the resultant valuation over the integers modulo $2^{64}$. At each stage $A$ is monic, $\deg B<\deg A$, and $v$ bits have already been charged. Factoring two out of $B$ charges $\deg A$ bits. Only precision modulo $2^{64-v}$ is needed. If $B$ reduces to the constant polynomial one modulo two the determinant is odd. Otherwise let $k>0$ be its degree modulo two. Prepare a monic factor $D$ of degree $k$ reducing to $B$ modulo two. For $B=qD+r$, $q\equiv1\bmod2$. Updating $D$ to $D+r/q(0)$ gains at least one bit of residual precision, because the new error before reduction is $r(1-q/q(0))$. Once the error vanishes to the required precision the quotient has odd resultant with $A$. Swap to $D,A\bmod D$ and continue. The program stops with an assertion if 64 bits would be insufficient.

The independent computation checks the binary nullity $k$ of multiplication by $H$ and whether the valuation equals $k$. Let $A=X^d+1$, $g=\gcd(A,H)\bmod2$, and lift $u=A/g$, $w=H/g$ from the binary ring as polynomials with coefficients zero or one. The kernel modulo two has basis the first $k=\deg g$ shifts of $u$. The cokernel is reduction modulo $g$. The map from kernel to cokernel obtained by lifting, applying $H$ and dividing by two is therefore multiplication by $(uH-wA)/2$ modulo $(2,g)$. It is invertible exactly when all even Smith entries have valuation one. Thus this check gives an exact second answer for 1,209 primes and detects the need for higher precision in 14 cases. Direct matrix elimination modulo $2^{64}$ also checks 179 determinants, including the seven examples.

Run [check-minus.sh](check-minus.sh) after [check-overlap.sh](check-overlap.sh) with the same nine directories and the overlap output as the tenth argument. [Axiom log](minus-checks.txt) · [Kernel replay](minus-kernel.txt). The six modules check parts of the reductions. The computations of relative class numbers, the global arithmetic, the Laurent series argument and the height approximation are not end-to-end Lean theorems.
