# Composite conductors without an index-prime assumption

[Dyadic lift](dyadic-lift.md) · [Prime class bound](minus-rank.md) · [Finite group lemma](CompositeLift.lean) · [Audit](audit-composite-lift.py)

**Paper argument.** A correction over an index prime can separate the conjugates into different valuation patterns. Keep the smaller-conductor component of the root of unity fixed. All remaining conjugates then have the same valuations over that prime, and lifting the binary expansion still has a large degree available. A determinant with integer entries makes the resulting test depend only on the coefficients and index.

## 1. Individual test

Use the admissible Lucas coefficients and odd-multiplicity witness of [the direct test](dyadic-lift.md#1-consequences), with $Q\not\equiv2\bmod4$. Let $N$ be odd squarefree composite and $n=N$ or $2N$, $n>30$. Put $q=\max\{\ell:\ell\mid N,\ \ell\text{ prime}\}$, $m=N/q$, $F=\mathbb Q(\zeta_N)$, $K=F^+$. Let $r$ be the binary rank of the narrow class group of $K$, $v=v_2(h^-(N))$ as computed in §4. Use either $t=r+1$ or $t=v+2$.

* If $q>m$, take $d=q-1$, $D=2$ and $i=1,\ldots,t$.
* If $q<m$, take $d=\varphi(N)$, $D=(N+1)^{2\cdot2^{\omega(N)}+3}$ and the first $t$ positive integers $i$ coprime to $N$. Require $\max i<N/2$. This direct alternative also applies whenever $m\nmid q-1$ and $m\nmid q+1$, even for $q>m$.

Write $a=\max i$, $S=\sum i$, $H_0=P^2+4|Q|$, $H=4H_0$. Put
$$
 u=\lfloor\log_2(DH_0^t)\rfloor,\quad
 L=4096t\lceil\log_2(2t)\rceil,\quad
 M=\max\{L^2/32,\lceil4\log_2(DH^t)\rceil\}.
$$
Then $n$ has a witness if
$$
 \begin{array}{ll}
 d>12au & (4\mid Q),\\
 d>300MSL & (Q\text{ odd}).
 \end{array}
$$
For prime $N$ use [the prime test](minus-rank.md). These are sufficient inequalities. They allow unbounded heights as the index grows when $v$ grows sufficiently slowly.

## 2. Why the correction disappears

Use $s=1,-1$ for $N,2N$. Write $c=2+s(w+w^{-1})$, $B=P^2-Qc$, and take $R=1$ for $4\mid Q$, $R=\epsilon c$ for even $P$, $R=-1+\epsilon s(w+w^{-1})$ for odd $PQ$, with $\epsilon=\pm1$ congruent to $-Q$ modulo four in the latter two cases. Thus $B\equiv R\bmod4$. Specialize $w$ to primitive $N$-th roots.

At a prime above $\ell\mid N$ the reduced $w$ has order $N/\ell>1$. If $B$ vanishes there then $\ell\nmid Q$ by coprimality, and Frobenius fixes or inverts $w$ since its trace is rational modulo $\ell$. Hence $N/\ell\mid\ell\pm1$. If $R$ vanishes, $N/\ell$ divides 2 or 6 and must be 3. In either case $N/\ell\le\ell+1$, so $N/\ell<\ell$ by oddness and squarefreeness. Thus $\ell=q$ and $q>m$. This includes the possible $R$ correction at $N=3q$.

In the direct alternative the preceding exceptions cannot occur ($m=3$ would divide $q-1$ or $q+1$). Use $w_i=\zeta_N^i$ then. In the relative alternative use
$$
                  w_i=\tau\zeta_q^i,\qquad \tau=\zeta_m .
$$
The test implies $t<q$ in this case. These roots have distinct traces since their $m$-components are identical of order $m>2$. They lie in one orbit under $\operatorname{Gal}(F/\mathbb Q(\tau))$, the inertia group at **every** prime above $q$. Indeed $q$ is unramified in $\mathbb Q(\tau)$ and totally ramified in $\mathbb Q(\zeta_q)$. These automorphisms fix each such prime and hence its contraction to $K$. This gives identical valuations of the $B_i$ there, and of the $R_i$ separately.

At any failure the square classes of ratios of $F_i=B_iR_i$ therefore define quadratic extensions of $K$ unramified at all finite places, by [the local argument](local-dimension.md#2-global-upper-bound). In detail, at two the values are units since $N>6$, and dividing $B_i$ by $R_i$ gives a unit congruent to 1 modulo four. Away from $2N$ a prime of $B_i$ fixes the trace in the prime field, so has degree one and is unique over its rational prime in the support of $B_i$. The root ratio there has order $n$ since it is $s w_i$ or its inverse. Its valuation in the norm of $B_i$ equals its valuation in $U_n$ by cyclotomic factorization and first occurrence, hence is even. The $R_i$ have no primes there.

The space of all such unramified quadratic classes has dimension $r$ by narrow class field theory. Complex conjugation belongs to no finite inertia group in $F/\mathbb Q$ since it acts nontrivially on each complementary conductor $N/\ell$. Thus $F/K$ itself defines a nonzero class in this space. Restriction to $F^\times/F^{\times2}$ kills this class, so the ratios in $F$ have rank at most $r-1$. The $F_i$ have rank at most $r$ there. This proves the existence of
$$
           y^2=\prod_{i\in I}F_i,\qquad y\in\mathcal O_F,\quad I\ne\varnothing
$$
since $t>r$ (see §4). Integrality follows by the monic equation. Working in $F$ costs no degree in the next step.

## 3. The lift over a smaller cyclotomic field

Apply [the dyadic lift, §§3–5,7](dyadic-lift.md#3-the-forced-branch) with $y$ in $F$. In the direct alternative this is literally the same proof with the composite coefficient bound $D$. In the relative alternative make the following changes.

1. Work over $A=\mathbb Z[\tau]$ in the variable $Z$ evaluated at $\zeta_q$. Put $w_i(Z)=\tau Z^i$. Use the substitution $\psi:\tau\mapsto\tau^2,\ Z\mapsto Z^2$ in all doubled factors. Then $\psi f\equiv f^2\bmod2$ and evaluation intertwines $\psi$ with the absolute Frobenius lift $\sigma_2$ on $F$. At every dyadic place $y/G$ is congruent to 1 modulo two since its square is, where $G=\prod_{i\in I}R_i$. Hence the forced-branch congruence and truncation apply unchanged to $Y=y\sigma_2(y)$, with $Y^2=W(\zeta_q)$, $W=\prod_{i\in I}F_i(Z)\psi F_i(Z)$. All Laurent radii are unchanged. Every coefficient twist has absolute value one under every embedding.
2. For odd $Q$ take $C=\prod_{i\in I} C_L(w_i(Z)^{12})^h$ with $C_L,h$ as in §4 of that proof. The denominator divisibility holds by substituting $v=w_i(Z)$ in $v^3R(v)R(v^2)\mid(1-v^{12})^4$, since $\tau$ is a unit. The same unit-circle bound gives house at most $2^{M/4}$, degree at most $114SML$. For $4\mid Q$ use separate series with $C=1$, retaining total order through $u$.
3. The ring $\mathcal O_F=A[\zeta_q]$ is free over $A$ on $1,\ldots,\zeta_q^{q-2}$ by the cyclotomic degree. For an element with coefficients $b_j\in A$ in this basis append $b_{q-1}=0$. Fix any embedding of $A$. If $f$ is the resulting polynomial, Fourier inversion gives
$$
 b_j=q^{-1}\sum_{k=1}^{q-1} f(\zeta_q^k)
        (\zeta_q^{-kj}-\zeta_q^{-k(q-1)}),
$$
where $b_j$ denotes its embedded value. The missing term $k=0$ cancels by subtraction. All evaluations are conjugates, giving coefficient house at most twice the original house. A coefficient divisible by $2^e$ of house $<2^e$ must vanish by the integer norm in $A$.

Consequently the same support argument gives the polynomial identity $T^2=Z^{2J}C^2W$. For odd $Q$, $J=9MS+3S$ and $2\deg C+4J\le276MSL<d$, with coefficient bound $D2^{M/4}H^t<2^M$. For $4\mid Q$, $J=3au$, $4J<d$, $3S\le2J$ and the coefficient bound is $DH_0^t<2^{u+1}$. The exponents $e$ used for divisibility are respectively $M,u+1$.

For $b=\max I$ choose $z$ satisfying $(\tau z^b)^2=s\gamma$, where $\gamma$ is the Lucas root ratio (take $\tau=1$ in the direct case). This gives a simple zero of the doubled $B_b$, since $\gamma\ne\gamma^{-1}$ and $z\ne0$. In $\mathbb C^\times$ modulo roots of unity it gives $[z]^{2b}=[\gamma]$ of infinite order. Every other $B$ zero would give $[z]^k=[\gamma]^{\pm1}$ with $0<k<2b$, impossible. All nonzero roots from $R,C$ are torsion. This contradicts the identity.

## 4. Computing a bound without class groups

Write $C_F,C_K$ for ordinary ideal classes and $C_K^+$ for narrow classes. Extension $j:C_K\to C_F$ is injective. Indeed if an extended ideal is $(\alpha)$, the unit $\alpha/\bar\alpha$ has all conjugates of absolute value one and so is $\pm\zeta_N^i$. Multiplying by a power of $\zeta_N$ makes the generator real or purely imaginary. In the latter case divide it by $\zeta_N-\zeta_N^{-1}$, a purely imaginary unit since $\Phi_N(1)=1$. The resulting generator lies in $K$, and extending fractional ideals is injective.

The norm $C_F\to C_K^+$ is well defined by positivity. Its image has index two. Indeed $F/K$ is quadratic unramified at finite places, hence a subextension of the narrow Hilbert class field. Norms are in the kernel of restriction to $F$ by the split and inert alternatives. Chebotarev in the narrow Hilbert field realizes each class in that kernel by a prime splitting in $F$, hence a norm. The kernel contains doubles, so the image modulo doubles still has index two. Norm kills $j(C_K)$ modulo doubles since an ideal extends and norms back to its square. Thus $2^{r-1}\mid |C_F|/|C_K|=h^-(N)$.

For the determinant put $k=\varphi(N)/2$, $L_0=N\varphi(N)$ and index rows and columns by $i,j$ in the units below $N/2$. With $[x]_c$ the positive residue of a unit modulo $c$, set
$$
 T_{ij}=\sum_{1<c\mid N}(N/c)\varphi(c)
      \big(2[ij^{-1}(N/c)^{-1}]_c-c\big).
$$
Then
$$
              h^-(N)=4N\,|\det T|/(2L_0)^k .
$$
In particular $v$ requires only integer arithmetic.

Indeed the relative class number formula (Washington, *Introduction to Cyclotomic Fields*, chapter 4) gives $4N\prod_{\chi\ {\rm odd}}(-B_{1,\chi^*}/2)$, with $\chi^*$ the primitive character inducing $\chi$ modulo $N$. There are $2N$ roots of unity and the Hasse unit index is two, since ratios of units with their conjugates include all squares of roots of unity and also $-1$ via the imaginary unit above. For the determinant take the eigenvector $\chi(j)^{-1}$ for each odd character, a basis by orthogonality. Pairing residues $a,-a$ replaces the sum against $2[a(N/c)^{-1}]_c-c$ on representatives by the sum against $[a(N/c)^{-1}]_c$ on all units. This contributes zero unless the primitive conductor $f$ divides $c$. Otherwise the contribution including the weight is
$$
 (N/c)\varphi(c)\varphi(N/c)c\ \chi^*(N/c) B_{1,\chi_c}
 =L_0\chi^*(N/c) B_{1,\chi^*}
                  \prod_{\ell\mid c/f}(1-\chi^*(\ell)).
$$
Here $\chi_c$ is induced modulo $c$, and the last step follows from the Euler factors at zero. Summing over $f\mid c\mid N$ gives $L_0 B_{1,\chi^*}$ since each prime of $N/f$ contributes $\chi^*(\ell)+(1-\chi^*(\ell))=1$. This accounts for imprimitive characters even when some Euler factors vanish.

## 5. Uniform consequence in the effective window

With $B=b^{10000}$ from [the effective theorem](effective-granville.md), suppose $\log N\ge700B$. At a failure both $r-1$ and $v$ necessarily exceed the following powers.
  
| Case | $4\mid Q$ | $Q$ odd |
|---|---:|---:|
| All odd squarefree composite conductors | $N^{0.035}$ | $N^{0.017}$ |
| $m\nmid q-1$ and $m\nmid q+1$ | $N^{0.27}$ | $N^{0.13}$ |

Indeed the [exception window](ExceptionWindow.lean) gives $|P|\le2e^V$, $|Q|\le e^{2V}$, $V\le e^{1000B}N^{-0.999999}\le N^{0.429}$. Hence $\log_2 H\le8N^{0.429}$. Take $t=r+1$ and suppose $r-1\le N^x$ for the corresponding table entry $x$. Then $t\le2N^x$, $L\le N^{x+0.001}$ since $8192\log_2N\le N^{0.001}$. In the direct case $2^{\omega(N)}\le N^{0.001}$, by taking primes below $2^{2000}$ as at most $2^{2000}$ factors and bounding the rest by $N^{1/2000}$ in the product of twos. Thus $\varphi(N)\ge N^{0.999}$, $\log_2D\le N^{0.002}$. Counting units up to $X$ by inclusion-exclusion gives at least $X\varphi(N)/N-2^{\omega(N)}$, so $a\le N^{x+0.003}<N/2$.

In both cases $u,M\le128N^{x+0.429}$ by the definitions. In the relative case $a=t$ and $S\le4N^{2x}$, so $12au\le3072N^{0.499}$ or $300MSL\le153600N^{0.498}$ in the relevant column. Both are below $\sqrt N-1<q-1$. In the direct case $S\le2N^{2x+0.003}$, so the corresponding bounds are $1536N^{0.972}$ and $76800N^{0.953}$, below $\varphi(N)$. This proves both rows since the direct hypothesis always holds when $q<m$. These are necessary rank conditions, with no assertion about their frequency or impossibility.

## Checks and limits

[CompositeLift.lean](CompositeLift.lean) verifies the index-two finite group inequality, loss of one dimension under restriction given a nonzero kernel class, disjointness of the smaller exponents after killing the twists by a common power, and the elementary size step for the correction. The class field, local and polynomial arguments and exponent estimates are on paper. Run `python3 -B audit-composite-lift.py` with SymPy. It compares the full integer class number quotient from the determinant against an independent exact product using Galois orbits of primitive characters and polynomial resultants on all 29 odd squarefree composite $17\le N\le165$. It checks the elementary correction and orbit conditions on 783 conductors below 3000. The character calculation also gives $v=0$ at $N=2157=3\cdot719$. For $P=1$, $Q=720$, the root ratio is nontorsion by its nonintegral rational trace. The prime $719$ already occurs in $U_3=-719$, yet the criterion gives $718>12\cdot2\cdot23=552$ for both indices $2157,4314$. This example illustrates the test and contributes no assumption to the proof.

The argument leaves $Q\equiv2\bmod4$ and large-rank cases open. A large determinant valuation is only a weak upper bound and need not reflect a large actual rank.
