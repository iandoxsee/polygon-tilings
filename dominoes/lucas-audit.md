# Internal audit of the Lucas multiplicity and prime-gap drafts

**Status.** This is an internal review conducted with extensive use of Astra.
The checks below revealed no counterexample or proof gap. The estimates
remain research drafts awaiting independent review. This audit takes the cited
classical theorems as inputs. It does not assess priority.

| Draft | Main question checked |
|---|---|
| [Lucas density](lucas-density.md) | Can the parameters, exponent and index vary together? |
| [Prime gaps](lucas-gaps.md) | Does the midpoint estimate cover every half-gap, including one? |
| [Pell boxes](pell-box.md) | Does a local test give a count in an ordinary interval? |
| [Pell tail](pell-tail.md) | Does the bound cover all large divisors of the same integer? |

## 1. Auxiliary primes and character sums

The numerical margin in the prime supply is small. With $M=8|AD|k$
and $|A|,|Q|,k\le(\log Y)^C$, we have $M\le40(\log Y)^{3C}$.
Bombieri–Vinogradov can be used at both endpoints since
$MY^{0.49}<\sqrt{Y/2}/(\log Y)^B$ eventually for every fixed $B$.
In the prime-counting version, an error $O(Y/(\log Y)^{3C+4})$
before multiplication by $\log Y$ suffices. For each $M$ the moduli $Mq$
are distinct. There is no need for one exceptional set of primes shared by
all $M$.

The Brun–Titchmarsh contribution in the dyadic version must use interval
length $Y/2$. The fraction of the initial logarithmic weight left by the
two principal estimates is at least

$$
1-0.49-2\log(0.51/0.40)+o(1)=0.02410764\ldots+o(1).
$$

When $q\mid M$, further powers above $v_q(M)$ have relative costs
$q^{-1},q^{-2},\ldots$ in the small-power range. For $q^j>Y^{0.1}$,
$j\ge2$, counting integers costs $O(Y^{0.975})$ in total. This follows
from $q^{-j}\le Y^{-0.025}q^{-3j/4}$. These errors, and the logarithmic
size $O_C(Y^{4/5}\log\log Y)$ of the product detecting $g^s=1$, are
all $o(Y/\varphi(M))$. Nondegeneracy makes this product nonzero.

For the Lucas character sum, alternating the shifts removes every factor
missing a coordinate. The character of the prefactor stays fixed since
$k\mid s$. Reducing the signed exponents modulo $k$ is harmless on the
sampled nonidentity subgroup elements because $R\nmid dT$ for $d\mid a$.
At the added identity the error in the mean is at most $2/R$.

To check the simple root, take $w$ of exact order $a$. The order of $w/G$
is prime to $T$. In the algebraic closure one can take an $sT^r$th root
of $w/G$ of order prime to $T$, then multiply by a primitive $T^r$th
root of unity. Only $j=r,d=a$ vanishes there, with exponent $1$ even
after reduction modulo composite $k$. Its derivative is nonzero since
$\ell\nmid asT$. The Pell argument uses the same reasoning with
$w^2/\sigma$ of order $a$ and $T$ odd. For Lucas the degree divided by
$\sqrt\ell$ is at most $kY^{-0.01}=o(1)$. The character need only differ
from one on a positive fraction of inputs. No assumption about equal
frequencies of the $k$ character values is needed.

## 2. From local tests to all divisors

For the interval weights the smallest mass inside a box coordinate is
at least $4/(\pi^2 H)>1/(4H)$. A nontrivial shift by $j/M$ has circular
distance at least $1/M\ge1/(2H)$ when $M\le2H$, so the Fourier argument
gives exact uniformity. Centering over the distinguished prime $R$ suffices
because it divides no other selected period. Shared small factors of the
periods cause no covariance. The possible loss is
$4^r(2^{r+2})^2=16\cdot16^r$ before division by the number of tests.

The following margins apply to both starting points in the tail argument.

* The Markov exponent is $5\log(3/2)-1/2>1.52$. The Lucas starting
  point gives $0.04+\log(20000)/20<0.536$ for the final power of $\log X$.
* The fraction of $W=\log\log X$ available for eligible intervals is
  at least $1/20-5(20000/19999)/300-o(1)>1/40$.
  The conditional chance of an empty interval is at least $1/40000$
  in the independent model. Their product gives $1/1600000$ before
  weakening to the stated $1/2000000$.
* Each retained valuation vector corresponds to $d\le Z^{5W}$. For
  truncation order $K\sim100W$ the relative floor error is
  $O((K+1) Z^{K+5W}\log Z/N)\ll X^{-1+o(1)}$ for $N\ge X$.
  Thus the comparison applies to a union of vectors, even when eligibility
  depends on earlier intervals.

For Lucas, $\log Y\ge4000(\log X)^{0.04}$ absorbs the total
$\exp(O_K(W^2))$ cost of the parameter and multiplier choices. In
particular $\omega(2AQDa)=O_K(W)$ uses the retained bound on $\Omega(a)$.
For each putative gap, sum over all candidate divisors using
$\Pr(m\mid n)\le1/m$ **without conditioning** on that gap. This order
avoids a dependence problem. The result controls a union of multiples.
It leaves convergence of the full exceptional reciprocal sum undecided.

## 3. Reflection and number fields

In the [reflection test](lucas-gaps.md#1-why-reflection-tests-a-fixed-gap)
assume $G^2\ne1$ and $R\nmid h$. Then the roots $g^{\pm h}/G$
are disjoint from their inverses. An intersection
would give $G^2=1$ or $G^2=g^{\pm2h}$. The latter is impossible because
$R\nmid 2h$ and $G^s=1$. At most six distinct $R>X^{0.15}$ divide
$h\le X$. For a target midpoint with $d\nmid t$, even at the ignored
residues $z=\pm h$ the centered score is negative because the failure
indicator is zero before subtracting its positive mean.

The two uses of splitting estimates have different quantifiers.

* For growing $d$, $[F_d:F_0]$ divides $d-1$, so a norm and Bézout's
  identity would descend a $d$th root of $g$ to $F_0$. Northcott excludes
  this for large $d$. The integrality used to control discriminants follows
  from the equation $x^4+(2Q-A)x^2+Q^2=0$ for both radicands.
  The two adjunctions give $|D_E|^{1/[E:\mathbb Q]}\ll_{A,Q,k}d^3$.
  The paired-zero logarithmic derivative is nonnegative at real
  $\sigma>1$ since the completed function is even about $1/2$ and each
  reciprocal $\left(\sigma-\rho\right)^{-1}$ has positive real part.
  Consequently the loss relative to the available weight is
  $O_{A,Q,k}(1/d+d\log d/\log Y)$. Choosing the constant in
  $d\asymp\varepsilon\log Y/\log\log Y$ small enough works uniformly.
* For fixed $d\mid h$, commutativity gives
  $\tau(\sigma x/x)/(\sigma x/x)=(\tau x/x)^{b-1}$.
  Hence $x^{b-1}/(\sigma x/x)$ is fixed, which bounds the depth of
  radicals by Northcott. The extension degree can therefore be chosen
  sufficiently large **before** invoking the fixed-field prime ideal
  theorem. This works for $d=2$ too. Then $t$ is odd and
  $4\mid\operatorname{ord}(\gamma)$ excludes $G^2=1$.

The second argument gives uniformity for even $h$ by always taking $d=2$.
It gives no such improvement at $h=1$. The first argument includes that
case without any assumption on the frequency of twin primes.

## 4. A sharper tail estimate suggested by the audit

**Proposed refinement for review.** Both the [Lucas density](lucas-density.md)
and [Pell tail](pell-tail.md) arguments allow $\delta=1/1000$ in place of
$1/2000000$. In the notation of either proof, let $\mathcal E$ be its
set of failing indices, taking the union over all permitted parameters
and exponents in the Lucas case. For sufficiently large $B$ uniformly
in positive integers $N$, the proposed estimate is

$$
\frac1N\#\{n\le N:\exists\,m\mid n,\ m>B,\ m\in\mathcal E\}
\ll (\log B)^{-1/1000}.
$$

The implied constant may depend on the fixed growth exponent in the
Lucas case. The point is to bound the sum of the actual logarithmic
contributions to the eligibility scores. Counting each prime occurrence
at its maximum possible cost loses much of the available saving.

Use the notation of the Pell tail proof on a scale $X<m\le X^2$, with
$W=\log\log X$. Keep the exclusions $\Omega_{X^2}(n)>5W$ and $p^2\mid n$
for $p>\exp(W^4)$. For both proofs take

$$
J=\lfloor0.21W\rfloor,\qquad t_j=(\log X)^{0.04}90^j,\quad 0\le j\le J.
$$

Here $0.04+0.21\log 90<0.985$, so $Z=\exp(t_J)$ still satisfies
$Z^{O(W)}=X^{o(1)}$. The same Bonferroni comparison applies, since
$\sum_{p\le Z}1/p\le W$ eventually. Work first with the independent
geometric valuations $V_p$. Call $j<J$ eligible when

$$
H_j=\sum_{p\le\exp(t_j)}V_p\frac{\log p}{t_j}\le2.
$$

Write $S=\sum_{j<J}H_j=\sum_{p\le Z} x_p V_p$. Each coefficient
$x_p$ is at most $D=90/89$ by geometric summation. Mertens' estimate
$\sum_{p\le u}(\log p)/p=\log u+O(1)$ gives
$\sum_{p\le Z} x_p/p=J+O(\sum_{j<J}1/t_j)=J+o(1)$.
The geometric generating function and convexity give

$$
\begin{aligned}
\log\mathbb E \exp(S/10)
&=\sum_{p\le Z}\log\frac{1-1/p}{1-e^{x_p/10}/p}\\
&=\sum_{p\le Z}\frac{e^{x_p/10}-1}{p}+O(1)\\
&\le \frac{e^{D/10}-1}{D}J+O(1).
\end{aligned}
$$

The remainder is bounded by a constant times $\sum_p p^{-2}$ since
$e^{D/10}<2$. Thus $\Pr(S>1.11J)\ll\exp(-0.00576J)$, using
$0.111-(e^{D/10}-1)/D>0.00576$. Otherwise at least $0.445J$ trials
are eligible. The conditional probability of no prime factor in
$(\exp(t_j),\exp(t_{j+1})]$ is at least $1/92$ by Mertens' product
theorem. The sequential argument in the original proof bounds the
probability of no success and at least $0.445J$ eligible trials by
$\exp(-0.445J/92)$. This step never conditions on the final value of $S$.
Both $0.21\cdot0.00576$ and $0.21\cdot0.445/92$ exceed $1/1000$.
The comparison for vectors of total valuation at most $5W$ transfers
the bound $O(\exp(-W/1000))$ to integers, including the original exclusions.

On success take $Y=\exp(22.4t_j)$. The small part of each divisor satisfies
$a\le Y^{2/22.4}$, with $2/22.4<0.09$. Every large prime exceeds
$Y^{90/22.4}$, with $90/22.4>4$, so dyadic boxes have length at least
$Y^4$ eventually. The factors $(1+\log a)(20\log Y)^r$ cost
$\exp(O(W^2))=Y^{o(1)}$, within the strict margin below $0.09$.
The Pell sum over small parts now costs at most
$Y^{-3/5+2/22.4+o(1)}\le Y^{-1/2}$. The Lucas sum still costs at most
$Y^{-1/2}$ by the same harmonic sum over $a$. Summing the scales as
before gives the proposed exponent uniformly in $N$. This remains an
asymptotic bound with no practical cutoff.

## Reproduction

Run the following from the repository root with Python assertions enabled.

~~~sh
python3 dominoes/lucas-check.py
python3 dominoes/pell-box-test.py
~~~

The reflection check was strengthened from unequal root sets to disjoint
root sets. All 19,044 reflection checks, 24,000 shift checks and 287,568
Pell residue tuples passed. These are finite algebra checks. They cannot
certify the asymptotic estimates or the external analytic inputs.
