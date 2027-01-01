# Uniform overlap from a short list of conjugates

[Prior product test](individual-collapse.md) · [Dimension test](local-dimension.md) · [Explicit supply](large-divisor-supply.md) · [Alternative without logarithm estimates](welch-gap.md) · [When signatures fail](projected-collapse.md)

**Research draft for independent review.** The old elementary gap required a log-product of auxiliary primes on the scale of $n\log(2|Q|)$ to cover every $P$. We give an alternative using small powers of the root of unity in the real cyclotomic field. For bounded square-class rank the new scale at $p,2p$ is
$$
                 7\log|Q|+O((\log p)^{19}).
$$
The coefficient of $\log|Q|$ is absolute even when the rank grows. We include both possible corrections. The method gives a uniform overlap criterion and a necessary rank bound on many prime indices. **It does not prove the universal assertion above 30.** We have no general upper bound on the required ranks at the indices supplied by the argument.

## 1. Exact criterion

Use $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$, nonzero coprime integer coefficients, $\Delta=P^2-4Q\ne0$, and $U_j\ne0$ for $j>0$. Assume $Q\not\equiv2\bmod4$. A failure at $n$ means no prime off the discriminant first occurs there with odd multiplicity. All logarithms are natural unless marked.

First let $n=p,2p$ with $p\ge17$ prime. Put $s=1,-1$ respectively, $d=(p-1)/2$, $K=\mathbb Q(\zeta_p)^+$, and let $r$ be the dimension of the narrow class group modulo twice itself. One may replace $r$ throughout by any upper bound on the dimension of the span of the **ratios** in §2, for instance the degree bound from [exact character orders](projected-collapse.md#2-keeping-every-good-odd-order). Put
$$
 T=r+1+\lceil\log_2(8d)\rceil,\qquad m=T,\qquad
 A=10^{40}m^{18}\log(2p).
$$
Assume $p-1>24m^2$. The new height bound at failure is
$$
                        \log|P|\le A+2\log|Q|.                         \tag{1}
$$
Let $L$ be the product of any finite set of distinct primes $\ell\equiv\pm1\bmod p$ satisfying
$$
                 p-1>2T+2(2T(T+1)+2)\sqrt{\ell}.                     \tag{2}
$$
Then a sufficient condition for a witness, uniformly in $P$, is
$$
             \boxed{\log L>\log 5+3A+7\log|Q|.}                       \tag{3}
$$
There is no assumption that a test prime is coprime to $PQ\Delta$.

The constants are deliberately large. The [Welch estimate](welch-gap.md) is much better for the small explicit examples. The improvement here is how (3) scales for growing indices and coefficients.

## 2. Reduction and composite extension

Define
$$
 \eta_i=\zeta_p^i+\zeta_p^{-i},\quad c_i=2+s\eta_i,\quad B_i=P^2-c_iQ .
$$
Use $R_i=1$ for $4\mid Q$, $R_i=\epsilon c_i$ for even $P$, and $R_i=-1+\epsilon s\eta_i$ for odd $PQ$, where $\epsilon=\pm1$ agrees with $-Q$ modulo four. At failure, the square classes of $(B_i/R_i)/(B_j/R_j)$ have span of dimension at most $r$ by the [unramified ratio argument](local-dimension.md#2-global-upper-bound). The reduction uses even valuations of ratios at every prime, including the unique prime above $p$, and congruence to one modulo four at two. In the even-$PQ$ cases all $R_i$ have the same square class by the cosine square or sine quotient identity. This does not require full signature rank.

Here and below one can use the following **general squarefree version**. For squarefree $n>30$ take $d=\varphi(n)/2$, $K=\mathbb Q(\zeta_n)^+$, replace $p$ by $n$ in the trace and $A$, and use $s=1$. Choose $T$ distinct positive unit representatives $i_1,\ldots,i_T\le m<n/2$. Assume the equal valuation parities over primes of $n$ from [the dimension test](local-dimension.md#1-statement) on these indices. This includes the case where all $B_i,R_i$ are units there. Assume $\varphi(n)>12\cdot2^{\omega(n)}m^2$. Replace (2) by
$$
 \ell\equiv\pm1\bmod n,\qquad
 \varphi(n)>2T+2^{\omega(n)}(4\textstyle\sum_j i_j+2)\sqrt{\ell}.
$$
Use $i_j=j$ and conductor $p$ in the prime formulation. For odd $n$, $2+\eta_i$ is a square by halving the index modulo $n$. For even $n=2N$, $2+\eta_i$ is a factor $2-\eta'_j$ at conductor $N$, and their ratios are squares by sine quotients. In the rest of the proof write $f$ for the conductor used ($p$ or $n$).

For either formulation all test primes must divide the same positive integer
$$
 D=\begin{cases}|P Q\Delta|&PQ\ \text{even},\\
 |P^2-(2+\epsilon)Q|&PQ\ \text{odd}.\end{cases}                      \tag{4}
$$
Nonvanishing follows from admissibility and the formulas at 3 and 6. Indeed otherwise [local independence](local-dimension.md#3-local-independence) on the chosen $T$ indices would require $r\ge T-1$. In the prime formulation use the argument there on primitive $p$th roots, replacing $t+t^{-1}$ by $s(t+t^{-1})$ in the two linear factors. Their possible common zero still requires the second displacement in (4) to vanish. The change of sign leaves all degrees and order arguments unchanged. Thus $L\mid D$. For $X=|P|$, $Y=|Q|$ we have $D\le YX(X^2+4Y)$. Inserting (1) gives (3) by contradiction. [branchLog and branchOverlap](BranchOverlap.lean) check this combination with the two arithmetic inputs supplied.

For (1) we can assume $X^2>16Y$. All $B_i$ are then totally positive. For odd $PQ$, the signs of the $R_i$ are independent, even modulo constant signs. Indeed at a real embedding indexed by $a$, with $0<a/f<1/2$, the first sign change for index $i$ occurs at $\theta/i$, with $\theta=1/6$ or $1/3$ independent of $i$. In any nonempty subset the largest index changes first. The intervals just before and after this change, cut off at zero, the next change or $1/2$, have length at least $1/(6m^2)$ by the explicit change locations. Each contains some $a/f$ with $(a,f)=1$ by inclusion-exclusion, whose interval error is at most $2\cdot2^{\omega(f)}$. Hence no nonempty product of these signs is constant. This contradicts the ratio rank bound, since the $T-1$ ratios to the first index are independent. For even $PQ$, the classes of the $B_i$ span a space of dimension at most $r+1$, and their ratios have rank at most $r$. This is the only remaining case.

## 3. Use the sign patterns that actually occur

Fix square roots $y_i$ of $B_i$ in an algebraic closure. For the first $t$ indices let $V_t$ be the binary vector space of even subsets $I$ such that $\prod_{i\in I}B_i$ is square in $K$. Write $E_t=|V_t|$. The even subset space has dimension $t-1$ and maps to the space of ratios, so $E_t\ge2^{t-1-r}$. For $I\in V_t$ the product $y_I=\prod_{i\in I}y_i$ is in $K$ and integral. These choices are coherent even if individual roots are outside $K$.

At each real embedding of $K$ the signs of $y_I$ form a character $\chi:V_t\to\{\pm1\}$ by total positivity of the $B_i$. Let $R_t^*$ count the distinct characters observed. Take the **first** $t$ with $E_t\ge8 R_t^*$. Such a $t\le T$ exists since $R_T^*\le d$. Adjoining one index at most doubles $E_t$, and restriction to earlier subsets shows $R_t^*$ cannot decrease. Thus with $E=E_t,\ R=R_t^*$ we have
$$
                       8R\le E<16R.                                 \tag{5}
$$
Keeping both inequalities is important. The first gives room for integer interpolation. The second guarantees that an actual sign pattern has low order of vanishing.

## 4. Interpolate in a formal root of unity

Write $Z$ for an indeterminate, $C_i(Z)=2+s(Z^i+Z^{-i})$, and let
$$
 S_I(Z,u)=\prod_{i\in I}\sqrt{1-C_i(Z)u}
$$
be formal series of constant term one. Choose integer polynomials $A_I(Z,u)$ of degree at most $t$ in $u$, symmetric Laurent polynomials of radius $M=2tm$ in $Z$, so that
$$
 F_\chi(Z,u)=\sum_{I\in V_t}\chi(I) A_I(Z,u) S_I(Z,u)
                    \equiv0\pmod{u^{2t}}                              \tag{6}
$$
for each of the $R$ observed characters. This is a polynomial identity in $Z$ at each of the stated orders, before any specialization.

There is a nonzero solution with each integer coefficient at most $2^{14t}$ in absolute value. Use the basis $1,Z^j+Z^{-j}$ for $1\le j\le M$. There are $E(t+1)(M+1)$ unknowns and at most $2tR(2M+1)$ equations because the series coefficient of order $j$ has radius at most $jm$. Twice the latter count is strictly smaller than the former. Multiply the equations by $4^{2t}$ to clear denominators, using $4^j\binom{1/2}{j}\in\mathbb Z$. The sum of absolute Laurent coefficients of $[u^j]S_I$ is at most $2^t8^j$: use $\|C_i\|_1=4$, $|\binom{1/2}{k}|\le1$ and multiply the resulting majorants at $1/8$. For a fixed output power of $Z$, summing over the shifted basis uses each Laurent coefficient at most once. Thus the cleared row sum is bounded by $4^{2t} E(t+1)2^t8^{2t}\le 2^{13t}$. The box of side $H=2^{14t}$ has two points with equal images by pigeonholing (here $t\ge4$). Subtract. [branchBox](BranchBox.lean) and [jetRoom](BranchHouse.lean) check the integer kernel and dimension steps.

## 5. Why the small expression cannot vanish

At $Z=\zeta_f$ some $A_I$ is nonzero, since $2M<\varphi(f)$. The same holds at any primitive conjugate. The $1-c_i u$ are independent modulo squares in $K(u)$ by their distinct simple zeros. Thus the formal radical monomials are linearly independent over $K(u)$. Form the product of $F_\chi(\zeta_f,u)$ over **all** $E$ characters, including those never observed. It is a nonzero polynomial of degree at most $3tE/2$. Indeed flipping any of the individual radicals permutes the characters. In the formal product before substituting their squares, only even powers of each radical can survive. Each factor costs at most $t$ in ordinary degree and $t/2$ in radical degree.

Consequently some observed $\chi$ has order $j\le24t$, by (5) and [shortBranch](BranchBox.lean). This order holds at every primitive conjugate since the Taylor coefficients are rational Laurent polynomials. Choose the embedding **having this sign pattern**, and write $\xi$ for its image of the primitive root under any extension. We need a lower bound for
$$
                b_j=[u^j]F_\chi(\xi,u)\ne0
$$
at that very embedding. A norm over $K$ would lose a factor comparable to $d$.

### A low-degree evaluation estimate

For a nonzero integer polynomial $G$ of degree at most $D_0\ge1$ with $\ell^1$ norm at most $H_0\ge2$, and $G(\xi)\ne0$, we use
$$
 \log|G(\xi)|\ge -10^{17}D_0^7(1+\log H_0)\log(2f).               \tag{7}
$$
This loose form follows from the Baker–Wüstholz theorem on linear forms in logarithms (A. Baker and G. Wüstholz, *Logarithmic forms and group varieties*, J. reine angew. Math. 442 (1993), 19–62).

Here are details to make the dependence on $f$ explicit. For each nonzero root $\alpha$ of $G$ its degree $D'$ is at most $D_0$ and its absolute logarithmic height is at most $\log H_0$ by the Mahler measure bound and multiplicativity. If $|\alpha-\xi|\ge1/(4f)$ this is enough. Otherwise choose $k$ giving $\xi=\exp(2\pi i k/f)$ and choose branches so
$$
 \Lambda=f\log\alpha-2k\log(-1)=f\log(\alpha/\xi),\qquad
          0<|\Lambda|\le2f|\alpha-\xi|.
$$
Use $|k|\le f/2$, $\log(-1)=i\pi$ and the short logarithm on the right. The chosen logarithm of $\alpha$ has absolute value below 4. If $\alpha$ is a root of unity of order $a$, then $a\le2(D')^2$ by $\varphi(a)\ge\sqrt{a/2}$ and the chord bound gives $|\alpha-\xi|\ge4/(af)$ for distinct roots. Otherwise apply the two-logarithm bound. In the standard normalization $h'(\beta)=\max(h(\beta),|\log\beta|/D',1/D')$ the constant $18\cdot3!\cdot2^3(32D')^4\log(4D')$ times $h'(\alpha)h'(-1)\log(4f)$ is less than $10^{16}(D')^6(1+\log H_0)\log(2f)$. The coefficient form has height at most $\log(4f)$. This bounds $-\log|\Lambda|$. Multiply the resulting distance bounds over all roots with multiplicity, using the nonzero integral leading coefficient. A zero root costs nothing. This proves (7).

For $F_\chi$ all coefficients of order $k$ have Laurent norm at most
$$
                   C\,8^k,\qquad C=2^{22t}(4m^2+1)
$$
by §4, and denominators dividing $4^k$. Thus $4^j b_j$ is, up to a power of $\xi$, the value of an integer polynomial of degree at most $2(M+jm)\le52m^2$ and norm at most $C\,32^{24t}$. In (7) we can use $1+\log H_0\le200m$. Including the denominator gives
$$
                         |b_j|>\exp(-A/2).                          \tag{8}
$$
For example $10^{17}52^7\cdot200<10^{32}$ and $t\le m$.

### The integral contradiction

Suppose $X>\exp(A)Y^2$. Set $u_0=Q/P^2$, so $8|u_0|<1/2$. Define
$$
  Z_0=X^{3t}\sum_{I\in V_t} A_I(\zeta_f,u_0)\,y_I/X^{|I|}.
$$
This belongs to the integers of $K$ by symmetry and $2\deg_u A_I+|I|\le3t$. At every embedding its value is $X^{3t}F_\chi(\xi,u_0)$ with that embedding's character. Because (6) holds at **every** observed character, all these values have absolute value at most
$$
             2C X^{3t}(8|u_0|)^{2t}
             =2C\,64^t (Y^2/X)^t<1 .
$$
At the particular embedding selected above, the terms after the first nonzero coefficient, upon division by $u_0^j$, have absolute sum at most $2C\,8^{24t+1}|u_0|<\exp(-A/2)$. Both strict inequalities follow from $A=10^{40}m^{18}\log(2f)$, $t\le m$ and $|u_0|<\exp(-2A)$. By (8) the integer is nonzero. This contradicts the norm, proving (1). [branchHouse](BranchHouse.lean) verifies the implication from a strict leading-term bound and the uniform conjugate estimates to the quadratic height inequality. It uses the number-field theorem that some conjugate of a nonzero algebraic integer has absolute value at least one.

## 6. What can be proved about the supply of tests?

The first consequence needs no global Lucas height theorem. The second uses that theorem and can tolerate a larger class rank. Neither assumes that large supplies and small ranks are statistically independent.

**Growing coefficient range.** For $\log x\ge10^{11}$, at least $0.01x^{0.58}/\log x$ primes
$$
              x^{0.58}<p\le x^{1-10^{-5}}
$$
have the following property. If $r\le p^{10^{-7}}$, all admissible $P,Q$ with $Q\not\equiv2\bmod4$ and $\log |Q|\le p^{0.000005}$ have witnesses at both $p$ and $2p$. More precisely, the large supply itself holds on that many primes, whether or not the rank hypothesis holds.

Indeed [the supply estimate](large-divisor-supply.md) gives at least $0.02x$ in total weight $(\log p)|\mathcal L_p(x)|$, where $\mathcal L_p(x)$ consists of primes $\ell\le x$ congruent to 1 modulo $p$. Discard primes $p$ for which the log-product $W_p(x)$ is at most $x^{0.000008}$. Their weight is at most $x^{1-0.000002}<0.01x$. One remaining prime accounts for at most $x^{0.42}\log x$. For these primes $T\le2p^{10^{-7}}$, $A\le p^{0.000003}$ under the rank bound. To check these inequalities use $v=\log p>5.8\cdot10^{10}$, $2v+6\le e^{10^{-7}v}$ and $40\log10+18\log2+\log(2v)\le0.0000012v$, both preserved as $v$ increases. All supplied auxiliaries satisfy (2), since $\sqrt x<p^{25/29}$, and (3) now holds. This proves a uniform overlap criterion as both the index and the allowed log-height grow. It does not guarantee even one supplied prime of small rank.

**No coefficient size restriction in an explicit interval.** For this application let $b$ and the lower index be as in [the earlier effective result](effective-granville.md). Set $B=b^{10000}$, $\kappa=0.999999$, $\log x=(1+0.000005)1000B/\kappa$. By [the decreasing-cap estimate](large-divisor-supply.md#5-matching-a-decreasing-height-cap) at least $0.01x^{0.58}/\log x$ primes in the same interval have
$$
                    W_p(x)>100 e^{1000B}p^{-\kappa}.
$$
At every such prime a failure at $p$ or $2p$ for **any** admissible coefficients with $Q\not\equiv2\bmod4$ implies
$$
                 r\ge\lfloor p^{1/16}\rfloor-1 .
$$
Indeed, for $n=p,2p$ put $V=e^{1000B}n^{-\kappa}>1$. Failure gives $X\le2e^V$, $Y\le e^{2V}$ by [exceptionWindow](ExceptionWindow.lean), hence $D\le16e^{5V}$. The Lean lemma [directOverlap](DirectOverlap.lean) checks the resulting contradiction given divisibility by all test primes. Some supplied prime must therefore miss $D$. Apply local independence at this prime to the first $\lfloor p^{1/16}\rfloor$ indices at conductor $p$, with the sign $s$ as in §2. Inequality (2) with this many indices holds since $1/8+25/29=229/232<1$. This direct argument uses only the old height cap and the new supply. It does not need the interpolation estimate. [branchUniform](BranchOverlap.lean) also provides a formal way to combine (3) with the old cap under the displayed arithmetic inputs.

This comparison is with the **pinned** effective window. It is not a lower bound on the strength of other choices of parameters in the height theorem. The rank condition on the particular primes supplied, coefficient cases outside the hypotheses and arbitrary squarefree supports remain unresolved. No new universal index cutoff is asserted.

## 7. Independent checks and reproduction

[Lean reports](overlap-checks.txt) · [Kernel replay](overlap-kernel.txt) · [Branch audit](audit-branch.py) · [Results](audit-branch.txt) · [Supply audit](audit-large-divisor.txt) · [Welch audit](audit-welch-gap.txt)

The branch audit uses synthetic class labels. It clears order $j$ by $4^j$ independently, so each such row in §4 is $4^{2t-j}$ times the corresponding tested row. This leaves the kernel unchanged. It checks the Laurent row sizes, sign orthogonality, an explicit integer solution and the orders and degrees in independently specialized finite-field models. The projected tests include an [independent norm implementation](audit-projected-direct.cpp). The analytic arguments, arithmetic identification of the classes, interpolation series estimates, and logarithm bound are paper arguments. No Lean module assumes the global conjecture. The formal implications have explicit inputs that remain to be proved in Lean.

The projected audit uses NumPy. Use the [individual build](individual-collapse.md#6-checks-and-scope) first, retaining its output directory as **individual**. Run with assertions enabled.

~~~sh
sh check-overlap.sh "$out" "$lucas" "$effective" "$construction" "$above" "$squarefree" "$neighbors" "$window" "$individual"
python3 -B audit-branch.py
python3 -B audit-large-divisor.py
python3 -B audit-welch-gap.py
python3 -B audit-projected.py
g++ -O2 -std=c++17 audit-projected-direct.cpp -o /tmp/verify-projected
/tmp/verify-projected
~~~
