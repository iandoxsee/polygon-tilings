# Two Padé approximations and a finite square root

The [square-index argument](square-index.md) uses two approximations because one might agree accidentally with the putative square root at the point being tested. **Their determinant is a nonzero monomial.** The only possible point of simultaneous agreement is zero.

Lean verifies the construction over the rationals, the exact integer multiplier, coefficient bounds and incompatibility over every characteristic-zero field. It also verifies an explicit estimate at each small place in [§4](square-index.md#4-the-contradiction) by finite polynomial identities. The Lucas witness theorem still depends on arithmetic arguments outside these files.

![Two Padé errors first occur at degrees five and three. The determinant has a single nonzero coefficient, at degree three.](pade-lean.svg)

The picture uses the rational normalization at $p=5$. The larger pair has degrees $(3,1)$ and $B=1-7X/8$. The smaller pair has degrees $(2,0)$ and $D=1$. For $g=(1-X)^{-1/2}$, the determinant
$$
 AD-LB=(A-Bg)D-(L-Dg)B
$$
has degree at most three and first term $5X^3/16$. This also excludes a common solution of $A(x)=yB(x)$ and $L(x)=yD(x)$ when one of the denominators vanishes.

## The first coefficient that survives

Use the rational $A,B$ of [§2](square-index.md#2-two-independent-padé-approximations) of degrees at most $a,b$, $a\ge b\ge0$, with $B(0)=1$. Write $(u)_n$ for the rising factorial and $c_k=(1/2)_k/k!$. At indices $a<k\le a+b$, the convolution $\operatorname{coeff}_{X^k}(Bg)/c_k$ is an alternating binomial sum of a polynomial of degree less than $b$. Taking $b$ finite differences gives zero.

At $k=a+b+1$ the same computation gives
$$
 \frac{\operatorname{coeff}_{X^k}(Bg)}{c_k}
 =k\sum_{j=0}^{b}(-1)^j\binom bj\frac{P(j)}{k-j},
 \qquad P(j)=\frac{(1/2-k+j)_b}{(1/2-k)_b}.
$$
Indeed the second ratio in the convolution is now $(-k)_j/(1-k)_j=k/(k-j)$. Subtract $P(k)$ in the numerator. The divided difference is a polynomial of degree at most $b-1$, or zero when $b=0$. Its sum vanishes. What remains is nonzero because $P(k)\ne0$ and
$$
 \sum_{j=0}^b(-1)^j\binom bj\frac1{k-j}
 =\frac{(-1)^b b!}{k(k-1)\cdots(k-b)}.
$$
The identity follows by induction using Pascal's rule. This gives exactness using only finite sums. The smaller pair of degrees $(a-1,b-1)$, when $b\ge1$, first misses at $a+b-1$, also the upper bound for the degree of the determinant. Its first nonzero term therefore determines the entire determinant.

**Integer bounds.** Multiply each rational pair by $2^b(a+b)!4^a$, using its own degrees. The first two factors clear $B$ by its rising-factorial formula. The last clears the convolution through degree $a$ since $4^j c_j=\binom{2j}j$. Before scaling, $|B_j|\le\binom bj$ and $|c_j|\le1$. Thus every coefficient after scaling has absolute value at most $4^{a+b}(a+b)!$.

## A finite alternative to local series

Let $p\ge5$, $N=p-1$, $G=\sum_{j=0}^N c_jX^j$, $F=1+X+\dots+X^N$. The coefficient recurrence gives $2(1-X)G'-G\equiv0\pmod{X^N}$. Differentiating $(1-X)G^2$ and using $G(0)=1$ gives $G^2-F=X^p S$.

Take $b=\lfloor N/4\rfloor$, $a=\lfloor N/2\rfloor+b$, $t=a+b-1$. Write $U,V$ for either integer pair and $H=4^{i+j}(i+j)!$ for its height bound at its own degrees $(i,j)$. Then $U-VG=X^t R$ for each pair. For any $y^2=F(x)$ this gives
$$
 (U(x)-yV(x))(G(x)+y)
 =x^t\left(R(x)(G(x)+y)+V(x)x^{p-t}S(x)\right).
$$
Both $R,S$ have degree at most $2N$. Their coefficients become integral on multiplication by $4^{2N}$ and have absolute values before that multiplication at most $(2N+2)H$ and $2N+2$ respectively. The same $S$ and $t$ work for both pairs. Lean checks these identities and bounds, and $p-4\le t\le p$.

## One choice of sign for both approximations

The Lean theorem `simultaneous` in [PadeLocal.lean](PadeLocal.lean) handles all the local choices. Let $v$ be **any** real-valued absolute value on a characteristic-zero field. Write $|z|_v=v(z)$. Suppose $x\ne0$, $|x|_v\le1/4$ and $y^2=F(x)$. Choose $z=y$ or $-y$ to maximize $|G(x)+z|_v$. The two possibilities differ by $2y$. Moreover $|y|_v\ge1/2$ follows from $y^2(1-x)=1-x^p$ by the triangle inequality. Thus
$$
 |G(x)+z|_v\ge |2|_v/4.
$$
The same sign works for both integer pairs. For each pair, with its own $H$, define
$$
 C_v(n,L)=(n+1)\left(\frac{4}{|4|_v}\right)^nL,\qquad D=2N+2.
$$
A polynomial of degree at most $n$, ordinary coefficient bound $L$ and denominators dividing $4^n$ has value of size at most $C_v(n,L)$ at $x$. Indeed $|m|_v\le |m|$ for integers $m$. Applying this to $R,V,S$ respectively gives
$$
 |U(x)-zV(x)|_v
 \le |x|_v^t\left(
 C_v(2N,DH) + \frac{4}{|2|_v} C_v(N,H)C_v(2N,D)
 \right).
$$
Lean verifies both estimates simultaneously and shows at least one of the errors is nonzero. The proof uses neither infinite series nor completeness. The denominator factor in $C_v$ deliberately treats the real and finite places uniformly.

**Consequence on paper.** At each fixed place the logarithm of the factor in parentheses is $O_v(p\log p)$ by the explicit factorial bound for $H$. This supplies the required small-place estimate. To reach the Lucas conclusion one must still control the total weight of places choosing a common sign, apply the product formula and identify the contributing primes.

## Lean files and scope

| Files | What to look for |
|---|---|
| [PadeRemainder](PadeRemainder.lean), [PadeCoefficients](PadeCoefficients.lean) | Finite differences, the reciprocal sum and the exact convolution endpoint |
| [PadeDet](PadeDet.lean), [PadePairs](PadePairs.lean) | Monomial determinant and explicit rational polynomials |
| [PadeIntegral](PadeIntegral.lean), [PadeHeight](PadeHeight.lean), [PadeIntegers](PadeIntegers.lean) | Integer polynomials, exact order, coefficient bounds and incompatibility |
| [PadeSquare](PadeSquare.lean), [PadeTails](PadeTails.lean), [PadeIndex](PadeIndex.lean) | Finite square root, bounded error quotients, degree choices and shared error identity |
| [PadeLocal](PadeLocal.lean) | Simultaneous small-place estimates, choice of sign and nonvanishing |

The namespace is `FirstPrimes.PadeDet`. The adjacent-pair theorems index the smaller pair by $(a,b)$ and the larger by $(a+1,b+1)$. The order statements use a finite Taylor polynomial of arbitrary sufficient length. The global number-theoretic steps remain outside these files.

Run `bash verify_pade.sh | diff - pade-lean.txt` here with the repository's Lean 4.24.0 toolchain. [The script](verify_pade.sh) builds in a temporary directory. [The recorded output](pade-lean.txt) reports 32 declarations using only propositional extensionality, classical choice and quotient soundness.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the mathematics, formalization and checks.
