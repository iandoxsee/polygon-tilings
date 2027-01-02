# A global test at three for the ordinary prime-index square

[Original target](reset35.md) · [The local implication](disk35.md) · [Arithmetic certificates](proof36.md) · [Lean recurrence](Benchmark36.lean) · [Lean rank test](Directions36.lean) · [Checks](benchmark36-checks.txt)

**The uniform benchmark remains open.** We obtained a criterion that uses a proved upper bound on the entire rational group, and an obstruction to getting that bound from the proposed tests alone. The computations concern rational points without a height limit. The argument uses two stress tests of one method. Both indices were already in the [earlier census](index-census.md).

## The target and the change of variable

For coprime nonzero integers $P,Q$ let $U_0=0$, $U_1=1$ and $U_{j+2}=P U_{j+1}-Q U_j$. Take any prime $p>30$ with $3\mid Q$. We want to exclude $U_p=m^2$ for an integer $m$. This is the ordinary positive square question. The signed alternatives and $p$ times a square are outside the benchmark. We need no additional hypotheses on signs for this reduction. In fact $3\nmid P$ rules out $P^2=Q,4Q$, and $U_p\equiv P^{p-1}=1\bmod 3$.

Set $d=(p-1)/2$, $e=d\bmod 2$, $g=\lfloor(d-1)/2\rfloor$ and $t=Q/P^2$. Define $f_p(t)=U_p(1,t)$ by the same recurrence over the rationals. Then
$$
 U_p(P,Q)=P^{2d} f_p(t).
$$
The square condition is equivalent to $f_p(t)$ being a rational square since a rational number with integral square is integral. The relevant punctured disc is $0\ne t\in 3\mathbb Z_3$. Excluding **all** rational points in that disc is sufficient. It strengthens the original task by dropping the square-denominator restriction on $t$. A point of the larger set need not give integer Lucas coefficients.

Use $x=1/t$, $s_i=2+\zeta_p^i+\zeta_p^{-i}$ and the smooth completion of
$$
 C:\quad Y^2=H(x)=x^{d+e} f_p(1/x)=x^e\prod_{i=1}^{d}(x-s_i).
$$
Here $\zeta_p$ is a primitive $p$th root of unity. The factorization follows by setting the characteristic root ratio equal to a primitive $p$th root and comparing leading coefficients. The $s_i$ remain distinct and nonzero at three by preservation of order. The curve has good reduction there. The two infinities have $Y/x^{g+1}=\pm1$. We choose the positive sheet by changing the ordinate sign.

## One criterion for every prime in the problem

Write $J$ for the Jacobian and take coordinates of its logarithm against $x^j dx/(2Y)$, $0\le j<g$. Write
$$
 W=\operatorname{span}_{\mathbb Q_3}\log J(\mathbb Q),\qquad
 W_0=(W\cap\mathbb Z_3^g)\bmod 3,\qquad b=(0,\ldots,0,1).
$$
A rational point in the punctured disc forces $b\in W_0$. Indeed the difference from the positive infinity is a rational divisor class, and the differentials there are $-t^{g-1-j}dt/(2\sqrt{f_p(t)})$. Divide the integral by $-t/2$. The constant terms give $b$ and all positive orders vanish modulo three since $i-v_3(i+1)\ge1$ for $i\ge1$. This uses the [one-anchor argument](disk35.md) at a good prime.

Suppose a descent gives an upper bound $r$ on the rank of $J(\mathbb Q)$, and we certify $r$ rows in $W_0$ which, together with $b$, have rank $r+1$. Then the benchmark holds. Indeed $\dim W_0=\dim W\le r$ by taking a saturated lattice, so the extra row is impossible. An upper bound on the logarithm dimension itself also suffices. This addresses points arbitrarily deep in the disc.

## What happened when we tried to break it

| Prime | Genus | Rank of first digits in certificate | Independent known directions after division | Rank with $b$ | Upper bound on rational rank |
|---|---:|---:|---:|---:|---:|
| 31 | 7 | 5 | 5 | 6 | 5 |
| 41 | 9 | 7 | 8 | 9 | 9 |

**At 31 the criterion works.** The [computer-assisted argument](proof36.md) gives rational rank five and excludes every rational point with $0\ne t\in3\mathbb Z_3$. Just using the ordinary rational anchors would have supplied only two independent directions in this computation. Rational sums of conjugate points supply the others.

**At 41 the descent cannot prove the required separation.** The two-adic sample digits already exhaust the maximum isotropic dimension, and the tests impose no further restriction on the classes that passed the real signs. Adding more samples of this kind cannot fix the bound. The first digits at three also conceal an eighth direction. We had to compute a further digit and divide a particular combination by three. The eight certified rows span the hyperplane perpendicular modulo three to
$$
                       (0,0,1,2,0,0,2,1,1).
$$
The last coordinate is nonzero. Consequently separation at 41 holds **if and only if** the global logarithm span has dimension at most eight. One further independent logarithm would fill the entire space and break this test. Neither possibility follows from the upper bound nine. The two-adic computation rules out automatic success of the proposed rank certificate. It does not disprove separation or the Lucas claim.

The uniform gap is now explicit. An argument using just the real signatures, the ordinary unit digits at two and more samples from the same local image cannot supply the necessary rank bound for all primes. Continuing this route requires a global constraint beyond that information. A precise test of such an idea is whether it forces the rational logarithms into the displayed hyperplane at 41 after saturation. A list of additional successful primes could leave this gap untouched.

## Verification boundary

[Benchmark36.lean](Benchmark36.lean) proves the normalization, exact equivalence for rational squares, reduction to the punctured disc and choice of sheet from the integer recurrence. [Directions36.lean](Directions36.lean) proves the general implication conditional on its arithmetic inputs, verifies both augmented matrices by explicit right inverses and proves the dimension equivalence at 41. The descent, Jacobian logarithm and interpretation of the polynomial certificates are paper arguments. The Python verifier checks the arithmetic independently and checks agreement with the rows supplied to Lean. The scope of the replay is the two new modules.
