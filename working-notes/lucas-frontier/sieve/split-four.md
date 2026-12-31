# An eventual Lucas witness when the exponent of two in Q is two or three

**Later update.** [The exact square criterion](square-criterion.md) now proves the full return-prime reduction in Lean, including exclusion of both previously retained orders, for $4\mid Q$ and $n>3$ under the real-root and coprimality assumptions. [The lattice argument](lattice-digit.md) gives a second route to the trace test. The [combined build](verify_lattice.sh) includes both. The construction of the cyclotomic lattices and coordinates remains open in Lean.

**Update.** The [Lean proof map and extended table](cutoff-lean.md) give a 48-fold improvement to the explicit threshold, more coefficient families and the precise remaining formalization gap. The original bounds below remain valid.


**Proof draft for independent review.** For coprime nonzero integers $P,Q$ write
$$
 U_0=0,\qquad U_1=1,\qquad U_{n+2}=P U_{n+1}-Q U_n,\qquad
 \Delta=P^2-4Q .
$$

**Claim.** Fix $P,Q$ with $\Delta>0$ and $v_2(Q)\in\{2,3\}$. Either sign of $Q$ is allowed. There exists $n_0(P,Q)$ such that for **every** $n\ge n_0(P,Q)$ there is a prime $\ell\nmid\Delta$ with
$$
      \ell\mid U_n,\qquad \ell\nmid U_1\cdots U_{n-1},\qquad
      v_\ell(U_n)\text{ odd}.
$$
This is the conclusion of [Granville, §7](https://arxiv.org/abs/1212.6306) for this family. His Theorem 3 treats $v_2(Q)=1$ with real roots in the convention $b=P,c=-Q$. The bound below is explicit. We do not obtain a universal bound of 30 for arbitrary coefficients.

**Uniform corollary.** If $Q=4u^2$ or $8u^2$ with $u$ odd, under the same real-root and coprimality assumptions, **every $n\ge25$** has a witness. Section 7 gives a slightly broader condition. There is no restriction on the factorization of $n$.

The [consecutive-index follow-up](runs.md) improves the size bound, sharpens the threshold to 13 for $Q=4u^2$ and gives thresholds for two more families.

**Example.** For $P=5,Q=4$ we have $U_n=(4^n-1)/3$. At $n=35$ a failure would force every entry in the picture to agree. The first and third entries already disagree. In fact $C_{35}=71\cdot281\cdot86171\cdot122921$.

**Why split the factor?** At a primitive $n$th root $Z^2$, the Lucas factor is
$$
 B=P^2-Q(Z+Z^{-1})^2.
$$
It is constant modulo four. But in a larger field its two factors for $Q>0$ are $P\pm\sqrt Q(Z+Z^{-1})$. Each has a visible digit at 2. Their digits had cancelled. For $Q<0$ a different split keeps all real signs positive.

At a failure the ratio of two corresponding factors has even valuations. Hilbert reciprocity then predicts a zero parity. We calculate that parity at 2 and show it cannot vanish for every ratio. Summing over carefully chosen lifts makes the calculation independent of how large a power of two divides $n$.

![At index 35 the required parity changes from zero at 1 to one at 3.](split-four.svg)

## 1. What failure implies for the final factor

Take $n=2^a N>12$ with $N$ odd. Assume $P>0$, changing alternating signs otherwise. Write $\alpha,\beta$ for the roots of $X^2-PX+Q$ and $C_n=\Phi_n(\alpha,\beta)$ for the homogeneous cyclotomic factor. At a failure
$$
            C_n\text{ is odd and has even valuations outside }n.       \tag{1}
$$
Two and the primes of $Q$ are excluded by the recurrence. An odd prime $p\mid C_n$ gives reduced root ratio of order $n/p^{v_p(n)}$ by reducing the cyclotomic polynomial. When $p\nmid n$ this gives a first prime outside the discriminant with the same valuation in $U_n$ as in $C_n$, necessarily even. If $p\mid n$ and the order exceeds two, the [real return argument](return-rank.md) gives a witness. Orders one and two require respectively $p\mid\Delta$ with $n=p^b$ and $p\mid P$ with $n=2p^b$. **We retain these two possibilities** in §2.

For clarity, the return input here only needs the $4\mid Q$ case. At order $h>2$ the prime $p$ is the largest prime of $n=hp^b$ since $h\mid p\pm1$. Its exponent in $C_n$ is one by lifting at $p$. No other index prime occurs. Choose positive odd $r$ nonsquare modulo $p$. For $m=n/p$, put $T_i(d)=U_{id}/U_d$. The sampled roots at $m$ coincide modulo $p$, giving $(T_r(m)/p)=-1$. Yet $(T_r(m)/C_n)=1$. In the product
$$
 C_n=\prod_{u\mid\operatorname{rad}(h)} T_p(m/u)^{\mu(u)}
$$
use $T_r(m)=T_{ur}(m/u)/T_u(m/u)$ in each Jacobi symbol. The sampled trace is odd and the sampled second coefficient is divisible by four. [Granville, Corollary 6.3](https://arxiv.org/abs/1212.6306) gives identical symbols for the two subscripts since their parity agrees. This contradicts $C_n=p$ times a square. See the linked argument for details.

## 2. Two positive factors

Put $q=Q/4$, $e=\max(4,2^a)$ and
$$
 c=\begin{cases}
   \sqrt q/P & Q>0,\\
   \sqrt{q/\Delta} & Q<0 .
 \end{cases}
$$
Let $D_0$ be the product of the odd primes at which $c^2$ has odd valuation, including negative odd valuations. Put
$$
 D=D_0/\gcd(D_0,N),\qquad M=ND,\qquad
 S=\zeta_{2e},\quad t=\zeta_M,\quad z=t^{M/N}.
$$
If $M=1$ replace it by 3 before taking $t,z$. Use the full cyclotomic field $L=\mathbb Q(S,t)$ and its maximal real subfield $K$. By the quadratic conductor formula $c\in L$. In particular the dyadic conductor divides eight. Write $\epsilon=\operatorname{sgn}(Q)$, so $\bar c=\epsilon c$ for complex conjugation. Take $Z=S^l z^j$ with $j$ a unit modulo $N$. Use $l=0$ if $a=0$, $l=2$ if $a=1$, and any odd $l$ otherwise. Then $Z^2$ has exact order $n$.

Set $A_{l,j}=1+2c(Z+\epsilon Z^{-1})$. Both this element and its companion with the minus sign lie in $K$ and are totally positive. Indeed $4|\sigma c|<1$ by $\Delta>0$ in the positive case and by $\Delta=P^2+4|Q|$ in the negative case. Their product is
$$
 \frac{B}{P^2}\quad(Q>0),\qquad
 \frac{B}{\Delta}\quad(Q<0),\qquad
 B=P^2-Q(Z+Z^{-1})^2 .
$$

**At a failure the ratios $A_{l,j}/A_{l',j'}$ have even valuations at all odd places.** In the real field $K_n$ of conductor dividing $n$ generated by $\xi=Z^2+Z^{-2}$, the norm of $B$ is $C_n$. At $p\mid C_n$ the vanishing of $B=P^2-2Q-Q\xi$ determines the reduction of $\xi$ uniquely in $\mathbb F_p$. Since $\mathcal O_{K_n}=\mathbb Z[\xi]$, exactly one degree-one place divides $B$ over $p$. Away from $n$, (1) gives even valuations there, which stay even in $K$.

At an odd place away from $n$ with $c$ integral the two factors are integral and cannot both vanish since their sum is 2. The normalizing denominator has even valuation there. Indeed for $Q<0$ an odd prime of $\Delta$ cannot divide $q$, so would make $c$ nonintegral. If $c$ is nonintegral the underlying prime divides $P$ or $\Delta$ and $B$ is a unit by the order test. The product has negative valuation independent of $l,j$. Both factors have the same half-valuation by their sum. These arguments also apply at index primes where $B$ is a unit.

It remains to check an index prime dividing $C_n$. By §1 either $n=p^b$ or $n=2p^b$. In $K_n$ there is one place over $p$, of ramification index $\varphi(n)/2>1$. In the first case $B=\Delta+Q(2-\xi)$, in the second $B=P^2-Q(2+\xi)$. In each case $2\mp\xi$ is a uniformizer, the relative norm of one minus a primitive $p^b$th root. Thus $B$ has valuation one independent of $j$. If $c$ is nonintegral the denominator has strictly larger valuation than $B$, so both factors again have equal negative valuations. Otherwise the product has fixed positive valuation. The same factor vanishes for every $j$, since upstairs $z^j\equiv1$ at $p$ and $l$ has only one allowed value. This proves the ratio assertion. At two the factors are units.

The test unit is
$$
                V=t^{-1/2}\frac{1-St^2}{1-St}\in K ,
$$
where the exponent $1/2$ is taken modulo the odd number $M$. Inversion verifies reality, and both binomials are units since their roots of unity have order $2eM$ with at least two distinct prime factors. Working at the full odd level $M$ is important. A test carried up from a smaller field could repeat an even number of times and disappear.

Use additive quadratic Hilbert symbols, with value zero for $+1$. Pair the ratio with $V$. Odd finite bits vanish by the valuation calculation, and infinite bits vanish by positivity. Thus the sum at two is zero. At two $A_{l,j}$ equals the relative norm of $1+2cZ$ modulo four since the omitted term is $4c\bar c$. A unit congruent to one modulo four pairs trivially with units, by the unramified quadratic equation $X^2-X-(u-1)/4=0$. The norm compatibility of Hilbert symbols, including split places, gives
$$
 \sum_{w\mid2\ {\rm in}\ L}[1+2cS^l z^j,V]_w
 \quad\text{independent of }l,j.                         \tag{2}
$$
The transfer uses a norm of a specific element. Simply extending the two original inputs to $L$ would lose the bit.

## 3. One coefficient computes the local symbol

At $w\mid2$ the completion of $L$ is an unramified dyadic field with $S$ adjoined. If $k$ is the residue field, the integers modulo two form $k[S]/(S^e-1)$ since the cyclotomic polynomial is $X^e+1$ and its translation by one is Eisenstein. For integral $x$ and $u$ of even valuation write
$$
                  L(x,u)=[1+2x,u]_w .
$$
Here $L(x,u)$ denotes a bit, distinct from the field $L$. This bit is additive in $x$ modulo two by the observation on units modulo four. For $x,v,1-v$ units, Steinberg's identity gives
$$
             L(x,1-v)=L(xv/(1-v),v).                             \tag{3}
$$
Indeed put $b=x/(1-v)$. Expand $L(x,-2b(1-v))=0$ using $L(b,-2b)=L(bv,-2bv)=0$. The valuation of 2 is even here.

We claim
$$
             L(x,S)=\operatorname{Tr}_{k/\mathbb F_2}
                         \big([S^{e/2}]\,x\big).               \tag{4}
$$
Use the representative of degree less than $e$. By additivity take $x=bS^j$ with $b$ a nonzero Teichmüller lift. For $e\ge4$ and odd $j$, $-2b$ is square since the field contains $\zeta_8$ and $b$ has odd order. The Steinberg identity $L(x,-2x)=0$ gives zero. For even $j$ descend to $S^2$ by the norm of the second input. That norm is $-S^2$ and $-1$ is square in the lower field. This reduces both $e$ and $j$ by half. At $e=2$ we have $S=i$. A constant gives zero since $i$ has norm one. For $x=bi$, Steinberg gives
$$
 [1+2bi,i]=[1+2bi,-2b]=[1+4b^2,-2b]_{\rm base}.
$$
The last bit is the trace of $\bar b^2$ in residue notation. Indeed $X^2-X-b^2$ defines the split or unramified quadratic algebra according to that trace, and $-2b$ has odd valuation in the unramified base. The trace is unchanged by squaring. This proves (4).

Odd roots of unity are squares. Applying (3) to the two binomials of $V$ and using (4), the bit in (2) is the residue trace of
$$
 [S^{e/2}]\ cS^l z^j
       \left(\frac{St}{1+St}+\frac{St^2}{1+St^2}\right)         \tag{5}
$$
in the ring modulo two. If $c$ is nonunit, (3) still holds by writing its input as the sum of two units, for instance $x=(1+x)-1$. This matters for $8\parallel Q$.

## 4. Summing the lifts

Write $f(X)=X/(1+X)$ and $F(X)=f(X)+f(X)^2=X/(1+X^2)$ over the binary field. Modulo two,
$$
 c=\begin{cases}
  S^{\delta e/2},\quad\delta=[q\equiv3\bmod4],&q\text{ odd},\\
  S^{e/4}+S^{-e/4},&2\parallel q .
 \end{cases}
$$
Indeed an odd rational dyadic unit congruent to 1 modulo four has a square root congruent to 1 modulo two in the unramified closure, by the quadratic equation of §2. For a unit congruent to 3 take out $i$. The odd denominators $P^2,\Delta$ are 1 modulo four. In the second case $\sqrt2=S^{e/4}+S^{-e/4}$ and multiplication by $i$ interchanges these monomials modulo two.

Use the following lists of $l$ in (2), adding the equations.
* For $a=0,1$ use the single permitted $l=0,2$ respectively.
* For $a\ge2$ and $q$ odd take every odd $l$ in $[1,e)$.
* For $a\ge2$ and $2\parallel q$ take every odd $l$ in $[1,e/2)$.

For a monomial $S^u$ of $c$ read the coefficient at $k=e/2-l-u\bmod e$, using $0\le k<e$. In $SX/(1+SX)$ it is $X^k/(1+X^e)$, up to an extra 1 at $k=0$ that cancels between the two binomials. Thus (5) summed over the list uses $z^j(H(t)+H(t^2))$, with $H$ as follows up to additive constants.

| Case | Exponents collected | $H(X)$ |
|---|---|---|
| Odd $q$, $a\le1$ | One of $0,2$ at $e=4$ | $f^4$ at 0, $F^2$ at 2 |
| Odd $q$, $a\ge2$ | All odd residues once | $F$ |
| $2\parallel q$, $a=2$ | $0,2$ at $e=4$ | $f^2$ |
| $2\parallel q$, $a=0,1$ or $a\ge3$ | All odd residues once | $F$ |

For example when $e\ge8$ and $2\parallel q$, the shifts by $\pm e/4$ differ by $e/2$, so the half-list covers all odd residues. The sum over all odd residues is $X/(1+X^2)$ by a geometric sum. This removes the dependence on $e$. Each resulting $H$ is a sum of powers of $f$ with exponents powers of two and has a pole at 1 of order at most four.

## 5. A parity that cannot stay constant

Assume $N>1$ in this section. Summing the residue traces in (2) is exactly summing over the primitive $M$th roots in $\overline{\mathbb F}_2$. Indeed two is unramified in the odd cyclotomic field and totally ramified in the added dyadic part. The residue embeddings at the different places enumerate the primitive roots once. For any fixed primitive $N$th root $x=t^D$, the sum of $f(t)$ over its primitive lifts is
$$
                    \sum_{d\mid D} f(x^{d/D}),
$$
where $1/D$ denotes modular inversion modulo $N$. To see this, write $t=x^{1/D}\rho$ with $\rho$ primitive of order $D$. Use inclusion-exclusion and $\sum_{\rho^d=1} f(Y\rho)= f(Y^d)$ for odd $d$, by logarithmic differentiation. The same holds for $H$ by Frobenius. Replacing $x^{1/D}$ by $x$ and relabeling $j$ by the unit $D$ therefore gives
$$
 \sum_{x\ {\rm primitive}\ N}x^j R(x)\ \text{constant for }(j,N)=1,
 \qquad
 R(X)=\sum_{d\mid D}\big(H(X^d)+H(X^{2d})\big).
$$
Doubling permutes the units. Replace $R$ by
$$
                  B_0(X)=R(X)+R(X^2)=
              \sum_{d\mid D}\big(H(X^d)+H(X^{4d})\big).
$$
The displayed sum now vanishes at every unit $j$, since squaring permutes the primitive roots.

Fix a primitive $N$th root $\xi$ in characteristic two and set $b(i)=B_0(\xi^i)$ for units, zero otherwise. Its additive Fourier coefficients at unit frequencies are zero. Each remaining frequency is divisible by a prime $p\mid N$, so its exponential is invariant under translation by $N/p$. Fourier inversion therefore gives
$$
                  \prod_{p\mid N}(1+T_{N/p})\, b=0,
                  \qquad T_h b(i)=b(i+h).
$$
One may replace each step by any nonzero multiple modulo its prime order. At a given unit $i$, for each singleton $p\parallel N$ choose a multiple making the shifted argument zero modulo $p$. Every corner using that step disappears, since the other steps preserve the $p$ coordinate. All repeated-prime shifts preserve unit status. Consequently, putting $J=\{p:p^2\mid N\}$,
$$
   \sum_{A\subseteq J} B_0\left(\xi^i\prod_{p\in A}\xi^{N/p}\right)=0
                    \qquad ((i,N)=1).                         \tag{6}
$$

View the left side as a rational function of $X=\xi^i$ with **fixed** offsets. It is nonzero. At a primitive $D$th root (use 1 when $D=1$), the unshifted $H(X^{4D})$ has a pole of strictly greater order than $H(X^D)$. No proper divisor contributes there. No nonempty offset contributes either, since its order is a nontrivial divisor of $N$, coprime to $D$. All denominators are nonzero at the inputs of (6), as the shifted inputs still have order $N>1$ coprime to $D$.

Clearing denominators gives degree at most $16\cdot 2^{|J|}\sum_{d\mid D}d$, using $(1+X^d)^{16}$ for each unshifted pair and its translates for other offsets. Therefore a failure requires
$$
                   \varphi(N)\le16\cdot 2^{|J|}\sigma(D),             \tag{7}
$$
where $\sigma$ is the divisor sum. For each odd prime power $p^b$, $\varphi(p^b)/2^{[b\ge2]}\ge\sqrt{p^b}$ by direct multiplication. Thus $N\le (16\sigma(D_0))^2$, also true for $N=1$.

## 6. An explicit bound for the power of two

Instead of summing over $l$, vary $l$ directly. Take $a\ge3$ and write $E=e$ for odd $q$, $E=e/2$ otherwise. For a monomial $S^u$ of $c$ use the odd representative $k=e/2-l-u\bmod E$ in $[1,E)$. This runs through **every** odd residue as $l$ varies. For even $q$ the two indices modulo $e$ are $k,k+E$. Their two coefficients combine since
$$
                (t^k+t^{k+E})/(1+t^{2E})=t^k/(1+t^E).
$$

**If $N>1$**, use (5) with $j=1$. In its second term relabel $t^2$ as $t$. The required constant in $k$ is
$$
       \sum_{t\ {\rm primitive}\ M}
       \frac{t^{M/N}+t^{(M/N)/2}}{1+t^E}\,t^k,                       \tag{8}
$$
with halving in the exponent modulo $M$. No numerator vanishes since $t^{M/N}$ has order $N>1$. If $E\ge 2M$, the available odd values of $k$ include a complete residue system modulo $M$. Distinct exponentials are linearly independent by the Vandermonde determinant, and none is the constant. Thus $E<2M$.

**If $N=1$**, the numerator in (8) vanishes. Replace $M$ by $\operatorname{lcm}(3,D_0)$, so $z=1$, and replace the test unit by
$$
               V'=S^{-1}(1-S^3t)/(1-St).
$$
Inversion again verifies reality and both binomials are units. The term from $S^{-1}$ vanishes by (4) because $l$ is odd and every exponent in $c\bmod2$ is even. For $1-S^3t$ the symbol in (3) uses $S^3$, giving the same bit as $S$, and the required exponent in the geometric series is now divided by three modulo $e$. This preserves the separation by $E$ in the two-term case. Consequently the quantity required to be constant for odd $k<E$ is
$$
       g(k)+g(3^{-1}k\bmod E),\qquad
       g(h)=\sum_{t\ {\rm primitive}\ M}t^h/(1+t^E),                 \tag{9}
$$
where the argument after modular division is in $[1,E)$. If $E\ge6M$, take $k=3h$ for $h=1,3,\ldots,2M-1$. Then $g(3h)+g(h)$ is constant on a full period. The frequencies of $g(3h)$ have order $M/3$, whereas those of $g(h)$ have order $M$ with nonzero coefficients. This is impossible by the same independence.

Combining both estimates, any failure with $n>12$ satisfies
$$
             n< 12D_0(16\sigma(D_0))^4.
$$
Indeed for $N>1$ we have $2^a<4ND_0$ including $a<3$, and for $N=1$ we have $2^a<36D_0$. This gives an explicit, deliberately loose threshold for the claim. The individual tests are much stronger.

## 7. A uniform threshold when $D_0=1$

This includes positive $Q=4u^2$ or $8u^2$ with odd $u$. Assume $n\ge25$. First let $N\ge7$. By (7) only the ten values below can survive. This list can be obtained by trying odd $N\le256$ or multiplying the local factors of $\varphi(N)/2^{|J|}$.

For a primitive-root sum write $T(j)=\sum_x x^j f(x)$ at order $N$. We have
$$
 T(j)+T(j-1)=\sum_x x^j=[\gcd(j,N)=N/\operatorname{rad}(N)]\pmod2 .
$$
The last equality follows from the prime-power Ramanujan sums. The unknown initial bit cancels from differences. In §5 with $D=1$, each row requires $T(j)+T(bj)$ constant on units, after a unit change of variable. Here $b=2$ for a single power of $f$ and $b=4$ for $F$ or $F^2$, since the two middle terms cancel. In each row below the given $j$ has a different bit from $j=1$.

| $N$ | 7 | 9 | 11 | 13 | 15 | 17 | 21 | 25 | 27 | 45 |
|---|---|---|---|---|---|---|---|---|---|---|
| $j$ for $b=2$ | 2 | 2 | 2 | 2 | 4 | 2 | 4 | 3 | 5 | 2 |
| $j$ for $b=4$ | 3 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 4 | 2 |

For $N=3,5$ we have $a\ge3$. At $N=3$ already $E\ge8>2N$. At $N=5$ only $E=4,8$ survive §6. Use (8) at $k=1$ with $t^j$ replacing $t$ in the numerator before halving. In order $j=1,2,3,4$ the bits are $0101$ and $1100$ respectively. For $N=1$ only $E=16$ survives (9), with $M=3$. Here $g(1),g(3),\ldots,g(15)$ are $11011011$. In particular $g(3)+g(1)\ne g(15)+g(5)$. These tiny calculations use $1/(1+X)=1+f(X)$ and the same recurrence for $T$, with $T(0)=\varphi(M)/2\bmod2$ by inversion. This proves the uniform corollary.

## Verification and limits

[FourierFilter.lean](FourierFilter.lean) proves the characteristic-two passage from constant coefficients on units to (6), including inversion and removal of singleton primes. See the [Lean output](fourier-filter-lean.txt) and [rebuild script](verify_split.sh). The local and global number theory, rational-function argument and explicit thresholds are paper proofs. Standard inputs include Hilbert reciprocity and norm compatibility of the local norm residue symbol, as in Neukirch, *Algebraic Number Theory*, Chapters VI–VII, and the real cyclotomic integer ring and ramification formulas in Washington, *Introduction to Cyclotomic Fields*.

Run `python3 audit_split_four.py` for finite checks of the tables and an independent screen of 244,360 sequence–index pairs. The screen covers odd $1\le P\le41$, $|Q|\le160$ in the claimed families of §1 with positive discriminant and coprime coefficients, at $3\le n\le300$. It removes every prime of $n$ from $C_n$ and tests the remaining integer for squareness. There are 175 failures. For example $P=19,Q=-136$ gives $C_{18}=14867^2$. These checks do not verify reciprocity or establish an eventual result on their own.

For $16\mid Q$ the element $c$ is already zero modulo two. For even $P$ our normalization by odd denominators fails, and for nonreal roots positivity fails. These are substantial missing cases.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs and checks. Independent mathematical review is pending. No priority claim is made.
