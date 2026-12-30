# A single index prime can handle unboundedly many other factors

**Proof draft.** The same binary polynomial occurs twice. The signs of a circular unit annihilate unramified characters, after squaring the operator. Those signs also give the coefficients of the Lucas factor at two. At a root where the polynomial is nonzero, the annihilator demands zero while the local calculation can force a nonzero answer. This uses the odd part of a cyclic group discarded in the [power-of-two argument](odd-blocks.md).

![The component at a cube root of unity survives every allowed factor.](odd-spectrum.svg)

## 1. A test on one prime

Let $P,Q$ be nonzero coprime integers, $P$ odd, with distinct characteristic roots of nontorsion ratio. Use $U_0=0,U_1=1$ and $U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ first dividing at the indicated index and to odd order. Both real and complex roots are allowed.

Let $N=mq>30$ be odd and squarefree, $q>3$ prime. In $G=(\mathbb Z/q)^\times/\{\pm1\}$ put $d=(q-1)/2$ and $h=[G:\langle2\rangle]$. Choose an odd positive primitive root $a$ modulo $q$. Write $r_j$ for the magnitude of the least absolute residue of $a^j$. In $\mathbb F_2[X]$ form
$$
 A(X)=\sum_{j=0}^{d-1}\lfloor a r_j/q\rfloor X^j.
$$
Suppose there is an **odd divisor $e>1$ of $h$** such that the cyclotomic polynomial $\Phi_e$ reduced modulo two does **not** divide $A$.

**Proposition.** There is a witness at both $N$ and $2N$ in either row.

| $Q\bmod8$ | Further conditions |
|---|---|
| $5,7$ | $3$ and every prime $r\mid m$ are non-$e$-th powers modulo $q$ |
| $4$ | Every prime $r\mid m$ satisfies $r\not\equiv\pm1\bmod q$ |

Non-$e$-th power means $r^{(q-1)/e}\not\equiv1\bmod q$. The first row includes Fibonacci. In that row **any primes except two and three already present in the index can also be raised to arbitrary positive exponents**, including $q$. Indeed [sampling](index-reduction.md) uses an odd stride $l$ prime to three, so $V_l$ is odd by the period three modulo two of the companion sequence, and $Q^l\equiv Q\bmod8$. This reasoning does not preserve $4\parallel Q$ in the second row.

Here are individual certificates. In each case three passes and $h=e$. The last column records the least exponent with nonzero coefficient of $A\bmod\Phi_e$.

| $q$ | $a$ | $e$ | Allowed fraction of nonzero classes for each other prime in row one | Least exponent |
|---:|---:|---:|---:|---:|
| 31 | 3 | 3 | 2/3 | 0 |
| 43 | 3 | 3 | 2/3 | 0 |
| 127 | 3 | 9 | 8/9 | 0 |
| 683 | 5 | 31 | 30/31 | 0 |
| 8191 | 17 | 315 | 314/315 | 1 |
| 87211 | 13 | 1615 | 1614/1615 | 1 |

For example $q=31$ works with both 5 and 7, so row one gives witnesses at $2^\epsilon3^\delta5^u7^v31^w$ for $\epsilon,\delta\in\{0,1\}$, $u,v\ge0$, $w\ge1$. One can include any number of further distinct noncube primes at this same $q$. Previously the power-of-two test required a size bound on the sum of weights and gave nothing at these six $q$, since the power of two in $h$ is only one. The fractions are per prime. They give no density claim for unrestricted indices.

## 2. What failure would force

Write $K=\mathbb Q(\zeta_N)^+$, $F=\mathbb Q(\zeta_q)^+$, $\zeta_q=\zeta_N^m$, $\eta_j=\zeta_N^j+\zeta_N^{-j}$, $\xi_j=\zeta_q^j+\zeta_q^{-j}$. Let $\sigma_i$ denote transport of indices by $i$ on $F$ and set $g=\sigma_a$. Take $E=F^{\langle\sigma_2\rangle}$, of degree $h$. Two splits completely in $E$. For the indices $N,2N$ let $s=1,-1$ respectively. Define
$$
 D=P^2-2Q-sQ\eta_1,\qquad
 Y=\begin{cases}
 D/((-scQ)(1+c\eta_1)), & Q\text{ odd},\quad c=\pm1,\ c\equiv sQ\bmod4,\\
 D,&4\parallel Q.
 \end{cases}
$$
Set $B=N_{K/F}Y$ and $C=N_{F/E}B$. In both cases $Y\equiv1\bmod4$ at two. Its digit $(Y-1)/4\bmod2$ is $1/(1+\eta_1)$ for odd $Q$, by [the normalization](odd-blocks.md#1-why-two-gives-a-useful-test), and $\eta_1$ for $4\parallel Q$.

Suppose a witness is missing. The ratios of conjugates of $B$ give quadratic characters unramified at all finite places, allowing the trivial character. This is the [block calculation](block-dichotomy.md#3-keep-only-the-largest-prime-in-the-field). To check the use of a possibly smaller $q$, an index prime $r\ne q$ dividing the cyclotomic factor would require $q\mid r\pm1$ by the [order calculation](comparison.md#1-isolate-first-appearances). In row one both signs are $e$-th powers. Row two excludes both directly. The reference $1+c\eta_1$ cannot vanish over such an $r$ since the reduced order retains $q>3$ and cannot divide six. At $q$ the prime of $F$ is unique, so valuations cancel in ratios. Scalar factors cancel as well. At two congruence to one modulo four suffices.

Let $W$ be the binary space of those characters and write $X$ for $g$. We use the [simultaneous annihilator](annihilator.md#2-a-simultaneous-annihilator-including-even-degree) in the form
$$
                        A(X)^2 W=0.
$$
For clarity, the real sign of $g^j u$ for $u=\zeta_q^{(1-a)/2}(1-\zeta_q^a)/(1-\zeta_q)$ is negative exactly when $\lfloor a r_j/q\rfloor$ is odd. Thus $A(X^{-1})$ kills the ordinary class group modulo squares by the cited argument. Its adjoint $A(X)$ kills characters split at infinity. For a finite-unramified character represented by $v$, Hilbert reciprocity with $u$ has trivial terms at every finite place. The parity of simultaneous negative embeddings is zero, so $A(X)v$ has positive sign at the chosen embedding. Applying this to each conjugate gives positivity everywhere, proving the square of the operator suffices. This is the [sign argument](dyadic-blocks.md#4-testing-the-rank-without-computing-a-class-group). No class number assumption enters.

Put $Z=(C-1)/4\bmod2\in\mathcal O_E/2$. Then
$$
                  A(X)^2(1+X) Z=0. \tag{1}
$$
Indeed taking norms sends the square identity for $gB/B$ to one for $gC/C$ in $E$. The digit is additive under multiplication of units one modulo four. At each completion $\mathbb Q_2$ a square unit is one modulo eight. This proves (1) directly, without inferring that all ratios are squares.

## 3. Calculating the same signs in the digit

The $h$ translates of $V=\operatorname{Tr}_{F/E}\xi_1$ form a basis modulo two. They sum disjoint sets of the $\xi_j$ indexed up to sign, which are independent since $\zeta_q,\ldots,\zeta_q^{q-1}$ form an integral basis in the full cyclotomic field. Thus identify $\mathcal O_E/2$ as a module with $\mathbb F_2[X]/(X^h-1)$ by taking $V$ to $1$.

For $4\parallel Q$ we have $Z=\sigma_m^{-1}V$, by inclusion-exclusion over the unit lifts of $1\bmod q$. All sums of powers of $\zeta_N$ over complete fibers of size greater than one vanish. Only exponents divisible by $m$ remain, giving $\xi_{1/m}$ before tracing to $E$.

For odd $Q$, put $y=\zeta_q$ on reduction, $R(y)=y/(1+y)$ and $T(y)=1/(1+y+y^{-1})=R(y)+R(y^3)$. The [lift sum formula](odd-blocks.md#2-the-digit-as-a-product-of-differences), valid for all $q>3$ and any intermediate field $E$, gives
$$
 Z=\tau\prod_{r\mid m,\ r\text{ prime},\ r\ne3}(1+\sigma_r^{-1})
        \operatorname{Tr}_{F/E}T(y),\qquad
 \tau=\begin{cases}1&3\nmid m,\\\sigma_3^{-1}&3\mid m.\end{cases}
$$
Here $T(y)$ is reduced in the real field. Three acts differently because cubing the lifts over a fiber of size divisible by three cancels the two sums defining $T$.

The key orientation check is
$$
                       R(y^a)+R(y)=gA(g)\xi_1.
$$
Indeed $R(y)=\sum_{k=2,4,\ldots,q-1}y^k$ by the geometric sum. In this basis the coefficient at $y^{a r_j}$ on the left is the difference modulo two between the parities of $r_j$ and the positive residue of $a r_j$. Since $a,q$ are odd this is $\lfloor a r_j/q\rfloor\bmod2$, and the negative exponent has the same coefficient. Pairing the two powers gives exactly $g^{j+1}\xi_1$.

Let $1\le j_3<q-1$ satisfy $a^{j_3}\equiv3\bmod q$ with the **exact sign**. Telescoping from $y$ to $y^{a^{j_3}}$ and tracing now gives
$$
 Z=\tau X A(X)(1+X+\cdots+X^{j_3-1})
      \prod_{r\mid m,\ r\text{ prime},\ r\ne3}(1+\sigma_r^{-1})V. \tag{2}
$$
Using only a logarithm up to sign could change a constant, since $R(y^{-1})=1+R(y)$.

Choose a primitive $e$-th root $\lambda$ in the algebraic closure of $\mathbb F_2$ with $A(\lambda)\ne0$. Such a root exists since $e$ is odd and $\Phi_e\nmid A$. Evaluation at $\lambda$ is valid because $e\mid h$. In (2) the geometric sum survives because $e\nmid j_3$, and the differences survive for the same reason applied to each other prime. In row two the monomial for $Z$ always survives. Thus (1) is impossible since $\lambda\ne1$. This proves the proposition.

## 4. The component at one

Equation (2) also explains the old weight bound and removes its congruence restriction on $q$. For odd $Q$ as in row one, put $b=2^{v_2(h)}$. For each prime $r\ne q$ let $w_r$ be the index of the subgroup generated by $r$ in the quotient of $G$ of order $b$. If
$$
                  w_3+\sum_{r\mid m,\ r\text{ prime},\ r\ne3} w_r < b
$$
then both indices have witnesses, with the same exponent extensions as row one. Indeed this excludes $r\equiv\pm1\bmod q$ for every $r\mid m$, so the ratio argument applies. We have $A(1)=1$ by Gauss's lemma for an odd primitive root. The multiplicity of $1$ in $X^h-1$ is $b$. Each difference in (2) has multiplicity $w_r$ since $w_r=\gcd(b,j_r)<b$ for any index logarithm $j_r$. The geometric sum has multiplicity $w_3-1$, compensated by $1+X$ in (1). Thus the inequality contradicts (1). At $q\equiv17\bmod24$ one recovers $w_3=1$. At $q=73\equiv1\bmod24$ we have $b=4,w_3=2$, so even this component gives further examples.

Run `python3 audit_odd_spectrum.py` with SymPy. The [audit](audit_odd_spectrum.py) checks the table and compares the complete digit formula with 346 direct sums over lifts, including cases where it gives no obstruction. The [Lean file](OddSpectrum.lean) checks the parity identity for the coefficient in §3 and the final nonvanishing of the product in (1) after substituting (2), with the nonvanishing factors as hypotheses. The product is written with differences, equivalent to sums in characteristic two. The block calculation, annihilator, field arguments and identification of the product remain paper inputs. From `../../lean` run `lake env lean -DwarningAsError=true ../lucas-frontier/sieve/OddSpectrum.lean`. Lean 4.24.0 reported only `propext`, `Quot.sound` and, for the product lemma, `Classical.choice`. No priority claim is intended. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, writing and checks.
