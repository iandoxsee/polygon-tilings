# Complex roots beyond the twice-odd coefficient case

**Proof draft.** A sign argument for fixed integer coefficients. The key is to keep the prime-power conductor in one coordinate. When $P$ is even or $4\mid Q$, a quadratic extension recovers the missing sign even at the first level. With both coefficients odd there is a second interval to subtract, and a possible quarter-turn symmetry. A short translation argument handles that symmetry once the conductor is sufficiently large.

Take nonzero coprime integers $P,Q$ with $\Delta=P^2-4Q<0$, and assume the quotient of the characteristic roots has infinite order. Write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime $\ell\nmid\Delta$ first dividing the sequence at $n$ and occurring in $U_n$ to odd order.

## Statement

Let $n=N$ or $2N$ with $N>12$ odd. Let $q\ge5$ be its largest prime, $H=q^{v_q(N)}$, $M=\operatorname{rad}(N/H)$. Choose **any** $h=q^d$ with $1\le d\le v_q(N)$ and $s=N/(Mh)$. Assume
$$
  2^j\equiv-1\bmod\operatorname{oddpart}(\varphi(h))
  \qquad\text{for some }j\ge0.
$$
Allow modulus one. Choosing $h=q$ uses only the condition on $q-1$ even when $q$ repeats, at the cost of putting the remaining powers in $s$. Write $\|x\|$ for distance to the nearest integer, and set
$$
 \theta=\frac1\pi\arccos\frac{|P|}{2\sqrt Q},\qquad
 \tau=\begin{cases}\theta& n=N,\\ 1/2-\theta&n=2N.\end{cases}
$$

* **Even $P$ or $4\mid Q$.** If $h>8M$, a missing witness forces
$$
   \min\big(\|s\tau\|,\,1/2-\|s\tau\|\big)\le 1/(Mh).
$$
* **Odd $P,Q$.** Take $h>12M$ if a prime dividing $N$ is $3\bmod4$, and $h>4000M^2$ otherwise. With $\epsilon=\pm1$ congruent to $-Q\bmod4$ at $N$ and $Q\bmod4$ at $2N$, set $\rho=1/6$ for $\epsilon=1$, $\rho=1/3$ for $\epsilon=-1$. A missing witness forces
$$
   \operatorname{dist}\left(\|s\tau\|,\{0,1/2,\|s\rho\|\}\right)
      \le 62/h.
$$

In particular, for fixed coefficients and fixed $s$ these tests give witnesses for all sufficiently large $h$ under the displayed conditions. Indeed $\theta$ is irrational. Taking $s=1$ allows an arbitrary squarefree cofactor subject to the size bound. The estimate deteriorates when $s$ varies and the rotated angle approaches a target. These results leave open arbitrary index primes and exponents, real roots, and [Granville's full eventual question, §7](https://arxiv.org/abs/1212.6306). For $Q\equiv2\bmod4$ see the [separate draft](sign-extension.md), whose conditions differ.

For instance $N=13\cdot17^b$, $b\ge2$, gives $h\ge289>8\cdot13$. The odd part of $\varphi(h)$ is $17^{b-1}$ and $2^4\equiv-1\bmod17$. Raising to successive seventeenth powers lifts this congruence. Both $P=1,Q=4$ and $P=2,Q=3$ give witnesses at $N$ and $2N$ for every such $b$. For these examples both angles lie strictly between $1/20$ and $9/20$, by direct comparison of sine and cosine.

![A pair of adjacent blocks is moved away from all four interval boundaries.](coefficient-signs.svg)

## 1. Arithmetic and the projected prefix

Suppose the witness is missing. Put $K=\mathbb Q(\zeta_N)^+$, $\xi=\zeta_N+\zeta_N^{-1}$, $A=P^2-2Q\mp Q\xi$, with minus for $N$. Use the following reference $R_0$.

| Case | $R_0$ |
|---|---|
| $4\mid Q$ | $1$ |
| $P$ even | $\eta(2\pm\xi)$, with plus at $N$ and $\eta=\pm1$ congruent to $-Q\bmod4$ |
| $PQ$ odd | $-1+\epsilon\xi$ |

Then $A/R_0\equiv1\bmod4$ at all dyadic places. The references are dyadic units since $\zeta_N$ retains order $N>12$ in characteristic two. By the [order and valuation argument, §1](class-growth.md), $A,R_0$ have even valuations at odd primes except possibly above $q$. To recall why, a prime $\ell$ dividing $A$ sees the order $n/\ell^{v_\ell(n)}$ of the reduced root ratio dividing $\ell\pm1$. For $\ell\nmid n$ it is a first divisor outside the discriminant, and the valuation of $A$ equals that of $U_n$ because vanishing specifies one degree-one place and no other cyclotomic factor contributes. For odd $\ell\mid n$ the other prime divisors of $n$ are smaller than $\ell$. For $R_0$ the order of the reduced root of unity divides 2 or 6. Thus only $q$ can contribute among the odd primes of its norm.

For $a\in(\mathbb Z/N)^\times$ equal to one modulo $N/H$, the automorphism $\sigma_a$ lies in inertia at $q$, so
$$
    D_a=\sigma_a(A/R_0)/(A/R_0)
$$
has even valuations at every odd place. Its signs constitute a binary vector $v_a$ on the Galois group, with negative sign encoded by one. Quadratic Hilbert reciprocity paired with each conjugate gives $v_a v_a^*=0$ in the binary group algebra, with star denoting inversion. Indeed odd-place symbols are trivial by even valuations, and the dyadic assertion follows from the local calculation below.

Project the signs of $A/R_0$ by summing over fibers to $(\mathbb Z/h)^\times/\{\pm1\}$. Up to an additive constant the resulting function is
$$
 F(y)=f_k(y)+f_{k_0}(y),\qquad
 f_k(y)=\sum_{\substack{|j|\le k\\j\equiv y\bmod h}}[\,\gcd(j,M)=1\,]\pmod2,
$$
where
$$
 k=\min(r,Mh-1-r),\qquad r=\lfloor N\tau\rfloor\bmod Mh .
$$
Take $k_0=0$ in the even cases, and apply the same folding to $\rho$ in place of $\tau$ otherwise. At $N$ the negative signs of $A$ form a prefix through $\lfloor N\theta\rfloor$ on representatives $1\le j<N/2$. At $2N$ they form the complement of the analogous prefix for $1/2-\theta$. For the odd reference use $-1+2\epsilon\cos(2\pi j/N)$, whose cutoffs give exactly the two values of $\rho$. Equality at a rational boundary never occurs on the units. Counting both signs of $j$ now gives the displayed sum. Since $q\nmid y$, coprimality to $N$ is exactly coprimality to $M$ on this progression even when $q\mid s$. Increasing the cutoff by $Mh$ adds two full periods and folding reflects the longer part, preserving parity. Precisely,
$$
 \left| k/(Mh)-\|s\tau\|\right|\le1/(Mh),
$$
and likewise for $\rho$. If $3\mid s$, the reference folds to zero or the full prefix, either of which is constant on units, so take $k_0=0$ in this case. Otherwise we may use $k_0=\lfloor Mh/6\rfloor$ or $\lfloor Mh/3\rfloor$ for the odd reference. If reflection at an exact integer boundary gives one less, the endpoint $Mh/3$ is divisible by $q$ and contributes nothing on units.

## 2. What reciprocity gives

The projected sign difference $F(ay)+F(y)$ still has zero autocorrelation. On a cyclic group of order $2^d e$ with $e$ odd such a vector vanishes if $d=0$, and otherwise vanishes after quotienting by the involution. Indeed its polynomial times the inverse-variable polynomial vanishes modulo $(T^e-1)^{2^d}$. Inversion is a Frobenius power on the $e$th roots by hypothesis. Thus each multiplicity is at least $\lceil2^d/2\rceil$.

Consequently $F$ is constant when $q\equiv3\bmod4$. If another prime $p\mid N$ is $3\bmod4$, project first onto the $p,h$ coordinates up to simultaneous sign and kill the odd-order part of the $p$ coordinate. The resulting group is the **full** cyclic unit group modulo $h$. Quotienting by its involution now gives $F(ay)+F(y)=0$ as well. All values of $a\bmod h$ are available by CRT.

Without any such prime the direct argument still gives
$$
        F(iy)+F(y)=c\qquad (q\nmid y),\qquad i^2\equiv-1\bmod h,             \tag{1}
$$
because $F(ay)+F(y)$ is invariant under $i$ for every $a$. For even $P$ or $4\mid Q$ we can do better.

## 3. Recovering the full sign for even coefficients

We may assume every prime of $N$ is one modulo four. Use the [quadratic extension construction](sign-extension.md) with
$$
 X=\zeta_N^u-\zeta_N^{-u},\quad 2u\equiv1\bmod N,\quad
 W=1+\lambda X,\quad
 (\lambda^2,R)=\begin{cases}(Q/\Delta,\Delta)&n=N,\\(-Q/P^2,P^2)&n=2N.\end{cases}
$$
The imaginary quadratic field of $\lambda$ is disjoint from $\mathbb Q(\zeta_N)$ because $-1$ is a square in the unit group modulo $N$, so all quadratic subfields there are real. Thus $L=\mathbb Q(\zeta_N,\lambda)^+$ has Galois group the full unit group, acting by fixing $\lambda$, and $\operatorname{Norm}_{L/K}W=A/R$.

Put $D=\sigma_a W/W$ for the same $a$ as before. Its odd valuations are even. In detail, $X$ is a unit there except when $N$ is a power of $q$ at $q$, where $v_q(X)=1/\varphi(N)<1/2$ in the normalization $v_q(q)=1$. At primes dividing the denominator of $\lambda^2$, $W$ therefore has the same valuation as $\lambda X$, invariant under conjugation. At numerator primes it is a unit. These cover odd primes of $RQ$. Elsewhere $W$ and its relative conjugate are integral with sum two. At a place dividing $W$, its valuation equals that of $A$ upstairs. Above $q$ when $q\nmid RQ$, the lift fixing $\lambda$ and the prime-to-$q$ component of $\zeta_N$ belongs to inertia, since that fixed compositum is unramified and the $q$-power cyclotomic field is totally ramified there.

**Dyadic step.** Write $v(2)=1$. If $v(x),v(y)>0$ and $v(x)+v(y)>2$, then $(1+x,1+y)=1$ locally. Indeed solve $b-xy b^2/4=1$ by Hensel at $b=1$. With $t=yb/2$ we get
$$
 (1+t)^2-(1+x)t^2=1+y.
$$
This proves the earlier claim for $D_a$ and its conjugates as well.

Write $D=U V$ as follows, using $\delta_a Z=\sigma_a Z/Z$.

| Case | $U$ | $V$ |
|---|---|---|
| $4\mid Q$ | $1$ | $\delta_a(1+\lambda X)$ |
| $P$ even | $\sigma_a X/X$ | $\delta_a(1+\lambda^{-1}/X)$ |

Here $U$ lies in $K$ and is a dyadic unit. At each place over two $V$ is one to precision $v\ge1$ because $v(\lambda)\ge1$ in the first row and $v(\lambda^{-1})\ge1$ in the second. Moreover there is a single $V_0\in K$ with $v(V-V_0)>1$ at all such places. If the indicated valuation exceeds one take $V_0=1$. At equality, dividing the small factor $\lambda$ or $\lambda^{-1}$ by two gives a unit whose square is an odd rational unit, hence whose residue is one. Replace $X$ by $Y=\zeta_N^u+\zeta_N^{-u}$, a dyadic unit with the same residue. Take $V_0=\delta_a(1+2Y)$ or $\delta_a(1+2/Y)$ respectively.

For any conjugate indicated by a prime, the product over all dyadic places of $L$ of $(D,D')$ equals one.

* For $(V,V')$ the local calculation permits replacing both entries by $V_0,V_0'$ because the errors have depth strictly greater than one. Symbols of two entries from $K$ multiply to one over places above each place of $K$, by the local norm formula and $[L:K]=2$. This also treats $(U,U')$.
* For $(U,V')$, the same formula replaces $V'$ by its norm down to $K$. That norm is one modulo four since before taking conjugate quotients the norm is $1-\lambda^2 X^2$ or $1-\lambda^{-2}/X^2$. A unit congruent to one modulo four pairs trivially with any unit. Indeed adjoining its square root gives a split or unramified algebra by the separable reduction of $T^2-T+(1-u)/4$ for that unit $u$. The other cross term follows by symmetry.

Hilbert reciprocity therefore gives zero autocorrelation for the signs of $D$ in the full group. Project to the full units modulo $h$ and quotient by the involution as in §2. Opposite pairs multiply to the relative norm, so this says exactly $F(ay)+F(y)=0$ since $R_0$ has constant sign in these cases. This proves constancy.

## 4. A quarter-turn cannot preserve distinct long blocks

Write
$$
 T_k(y)=\{t\in\mathbb Z:-k\le y+th\le k\}.
$$
Extend the formula for $F$ to all integers, omitting the second term if $k_0=0$. The sets of $t$ change only at the boundaries $-k,k+1,-k_0,k_0+1$ modulo $h$. Between consecutive boundaries the formula reads a fixed word of period $M$, evaluated at $y\bmod M$, since it just counts the terms prime to $M$. We keep absolute integer coordinates, including when crossing a multiple of $h$.

When $F$ is constant on the units, every block of at least $2M$ consecutive integers without internal boundaries reads the same constant word. For each residue modulo $M$ at least one of two successive lifts avoids $q$.

We claim the same for blocks of length at least $10M$ under (1) when $h>4000M^2$. Take any two neighboring long blocks on the integer line, allowing short blocks between them. The last $10M$ points of the first and the first $10M$ of the second span at most $50M$ consecutive integers, since there are at most three intervening short blocks. Put $\delta=iM$. Translate this span by
$$
       0,\ \delta,\ 2\delta,\ 3\delta,\ 4\delta.
$$
The images modulo $h$ are disjoint. A difference $j\delta$ with $1\le j\le4$ cannot have a representative $|d|\le50M$, since the positive integer $d^2+j^2M^2$ would be divisible by $h$ yet smaller. One image therefore sees no boundary and reads a single word.

For its translation $j\delta$ we compare each source window with that same target word. At a point $y$ with $q\nmid y(y+j\delta)$, equation (1) gives
$$
 F(y)+F(y+j\delta)=F(iy)+F(iy-jM).
$$
The right side vanishes unless a boundary is crossed. At most four points per window are lost to crossings. Indeed for a fixed boundary two such points would give $0<|d|\le10M$ with $id$ represented by $|e|\le4M$, impossible since $h\mid d^2+e^2$. Each residue modulo $M$ occurs ten times in either window. Avoiding the two forbidden classes modulo $q\ge5$ leaves at least six occurrences, so at least one survives. Thus the two source words coincide, both being the same shift of the target word.

All long blocks consequently read the same word. Going forward $h$ shifts that word by $h$ modulo $M$ because $F$ is $h$-periodic, and $\gcd(h,M)=1$. The word is constant. This argument concerns the extended formula on long blocks; it need not identify the values on every short block.

## 5. Comparing the two lengths

Restrict to $1\le y\le(h-1)/2$. Each cutoff gives at most one internal boundary here. On each of the at most three pieces, $T_k$ is a consecutive interval of length between zero and $M$, centered at $0$ or $-1/2$ when nonempty. Call a piece long at length $2M$ in the direct constant case and $10M$ in the quarter-turn case. In either setting all long pieces read the same constant word.

Suppose first $M>1$. Let $z$ have order $M$ in an algebraic closure of $\mathbb F_2$. The Fourier sum of $[\gcd(y,M)=1]$ against $z^y$ equals one by inclusion-exclusion, since only the term for multiples of $M$ survives and $M$ is squarefree. A constant word has zero Fourier sum. On any long piece we deduce
$$
    \sum_{t\in T_k}(z^{-h})^t=\sum_{t\in T_{k_0}}(z^{-h})^t, \tag{2}
$$
with right side zero if the reference is omitted.

When the reference is omitted, there are at most two pieces and at least one is long. Its $T_k$ has length zero or $M$ by (2), and the constant word is zero since $\varphi(M)$ is even. Length zero implies $2k+1<h$ and length $M$ implies $2k+1>(M-1)h$. In the direct case these force $k=0$ or $k=(Mh-1)/2$. Indeed a nonempty short interval would give a lone unit at $j=1$, and a nonempty short complement would give a lone missing unit at $j=(Mh-1)/2$, contradicting constancy on all units. In the quarter-turn case the shorter of $k,(Mh-1)/2-k$ is less than $10M$, because it is the length of the piece with $1$ or $M-1$ terms respectively, forbidden on long pieces by (2).

For the genuine reference $k_0=\lfloor Mh/6\rfloor$ or $\lfloor Mh/3\rfloor$, its $T_{k_0}$ has length strictly between zero and $M$ on this half. This follows by counting residues in $2k_0+1$ consecutive integers; at $M=3$ the two lengths on this half are $1,2$. Both sides of (2) are therefore nonzero. Put $w=z^{-h}$, of order $M$. The two intervals must have the same center, since replacing $w$ by $w^{-1}$ in the interval sums multiplies them by $1$ or $w$, respectively. For clarity, (2) holds for **every** primitive root, including its inverse. For a fixed center equality of sums gives equality of the pairs
$$
      \{w^a,w^{b+1}\}\quad\text{for intervals }[a,b].
$$
Indeed the sums of the pairs agree after multiplying (2) by $1+w$, and their products agree by the common center. The lengths are thus equal or opposite modulo $M$. Opposite unequal lengths would sum to $M$, impossible because the two lengths have the same parity. Hence $T_k=T_{k_0}$ on every long piece.

At least one piece is long since $h>12M$ in the direct odd case and $h>4000M^2$ in the quarter-turn case. Equality on one piece implies $2|k-k_0|<2h$ by counting the terms of the two concentric intervals in a single residue class modulo $h$. Thus at each residue the discrepancy of lengths is at most two. There are fewer than $30M$ points on short pieces in the positive half. Reflection accounts for the negative half, with residue zero left over. Consequently
$$
      2|k-k_0|\le2(60M+1).
$$
Each folded real length minus its integer cutoff lies in $[0,1]$, by the floor and reflection formula. Thus $|\|s\tau\|-\|s\rho\||\le62/h$.

For $M=1$ we have $3\nmid s$ and $F$ on the positive half is simply one prefix, or the difference of two prefixes. A single constant prefix on the units has $k=0$ or $(h-1)/2$ since both endpoints of the half are units. For two prefixes and $h>124$, a segment of length at least $h/6-1$ has both indicators equal, since the reference ends at $\lfloor h/6\rfloor$ or $\lfloor h/3\rfloor$. Thus the common long-piece value is zero and $|k-k_0|<10$. For $h\le124$ the stated odd-case bound is automatic. This completes the estimates.

[Reproducible checks](audit_coefficient_signs.py) test the word identities, boundary cases and a few exact Lucas factors. The proof relies on the cited local and cyclotomic arguments. It has no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the proof draft and checks.
