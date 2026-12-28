# Negative discriminant and a fixed finite set of prime factors
> See [the height argument](../heights.md) for stronger arithmetic conclusions, including unbounded powers of two. This separate elementary Fourier argument may help with sign correlations at other levels. [QuarterLaw.compare](../../lean/FirstPrimes/QuarterLaw.lean) now checks the underlying symbol comparison.

**Working proof for independent audit.** The argument below uses the standard local Hilbert symbol formula and Hilbert reciprocity. Section 5 gives an alternative using the project's matrix lemmas. It avoids a positivity assumption by retaining every real sign. It has not been checked in Lean. No claim of priority.

**Claim.** Let $U_0=0,U_1=1,U_{n+2}=P U_{n+1}-Q U_n$ for coprime nonzero integers $P,Q$ with $P^2-4Q<0$, and suppose the ratio of the two roots is not a root of unity. Fix $a\ge0$ and a finite set $S$ of odd primes. For every sufficiently large $N=2^a m$ with $m$ supported on $S$, there is a prime $l$ away from the discriminant such that $N$ is the first positive index of $l$ and $v_l(U_N)$ is odd.

The exponents of the odd primes can grow independently. The cutoff can depend on the sequence, $a$ and $S$. This result does not handle a growing set of odd prime factors, unbounded powers of two or density one among all indices.

## 1. The sign correlation

Assume first $Q$ is odd or $4\mid Q$. Suppose infinitely many failures occur. Pass to a subsequence
$$m=D M,\qquad M=\prod_{p\in A}p^{e_p},$$
where $A$ is nonempty, each $e_p\to\infty$, $D$ is fixed and $(D,M)=1$. This is possible because $S$ is finite. We may assume $m>3$.

Write $\alpha,\beta$ for the roots, $V_n=\alpha^n+\beta^n$, $\zeta=e^{2\pi i/m}$, $\xi=\zeta+\zeta^{-1}$ and $K=\mathbb Q(\xi)$. Take
$$
B=b+v\xi=\begin{cases}
P^2-2Q-Q\xi & a=0,\\
V_{2r}+Q^r\xi & a\ge1,\quad r=2^{a-1}.
\end{cases}
$$
Pairing conjugate factors gives $N_{K/\mathbb Q}B=\Phi_N(\alpha,\beta)$ with homogeneous cyclotomic notation. Indeed at $a\ge1$ the primitive $2^a m$-th roots are precisely those whose $r$-th powers are negatives of primitive $m$-th roots. The paired product at each place is $(\alpha^r+\zeta^j\beta^r)(\alpha^r+\zeta^{-j}\beta^r)$. For $a=0$ use the pair with minus signs and $r=1$.

For any integer $y$ prime to $m$, take $F_y=\zeta^y+\zeta^{-y}$. This is a unit, since $F_y=\zeta^{-y}(1+\zeta^{2y})$ and $(1-z^2)/(1-z)=1+z$ has norm one by conjugacy for any nontrivial root $z$ of odd order. Its real sign bit at $j$ is $H(jy/m)$ with
$$H(t)=[1/4<\{t\}<3/4].$$
Choose $R\equiv B\pmod{4\mathcal O_K}$ as follows.

| Condition | Reference $R$ |
|---|---|
| $P,Q$ odd and $v\equiv1\pmod4$ | $\xi-1$ |
| $P,Q$ odd and $v\equiv3\pmod4$ | $-1-\xi$ |
| $P$ even and $Q$ odd | $v_0(2+\xi)$, where $v_0=\pm1$ is congruent to $v$ modulo 4 |
| $4\mid Q$ | $1$ |

Here $V_{2r}=V_r^2-2Q^r$, and for dyadic $r$ the parity of $V_r$ is that of $P$. Thus $b\equiv3,2,1\pmod4$ respectively in the odd-odd, even-odd and $4\mid Q$ cases.

Both $2+\xi$ and $\xi-1$ are units, as they are respectively $(1+\zeta)(1+\zeta^{-1})$ and $\zeta^{-1}(1+\zeta^3)/(1+\zeta)$. The remaining reference $-1-\xi=-\zeta^{-1}(1-\zeta^3)/(1-\zeta)$ has odd norm. To check this, the full cyclotomic norm of the ratio in absolute value is $\Phi_{m/g}(1)^{\varphi(m)/\varphi(m/g)}/\Phi_m(1)$ with $g=(3,m)$. Thus $-1-\xi$ is a unit unless $m=3p^i$ with $p$ odd prime and $i\ge1$, allowing $p=3$. Its absolute norm is then $p$. At the prime dividing this reference we have $\xi\equiv-1$, so $F_y\equiv-1$ for every unit $y$ because the polynomial trace $V_{|y|}(\xi,1)$ in the minus convention is $-1$ there whenever $3\nmid y$. Thus the odd local symbol is independent of $y$.

The sign bit discrepancy
$$
f(t)=[b+2v\cos(2\pi t)<0]+[R(2\cos(2\pi t))<0]\quad\text{in }\mathbb F_2
$$
is an even step function. Here $R(X)$ is the indicated linear polynomial. The first indicator has two jumps at $\pm\eta$ with $\eta$ irrational. Indeed $-b/v$ is $\gamma+\gamma^{-1}$ for $\gamma=\alpha/\beta$ if $a=0$ or $\gamma=-(\alpha/\beta)^r$ otherwise, on the unit circle and not a root of unity. All jumps of the second indicator have rational coordinates. At an isolated zero of a reference one can assign the one-sided limiting value if both agree. No such zero occurs at a unit place when $m>3$.

We explain why failure forces the function
$$
C(y)=\sum_{j\in (\mathbb Z/m)^\times/\{\pm1\}} f(j/m)H(jy/m)
\qquad\text{in }\mathbb F_2 \tag{1}
$$
to depend only on $y$ modulo $D$ up to sign.

First, at dyadic places $B,R$ are units and $B/R\in1+4\mathcal O$. The algebra obtained by adjoining its square root is split or unramified by the separable reduction of $T^2-T-(B/R-1)/4$. Units are local norms, so the Hilbert symbol of $B/R$ against $F_y$ is trivial there. At each real place it gives the bit in (1). At an odd prime ideal the other entry $F_y$ is a unit, so only an odd valuation of $B/R$ matters, in which case the bit is the quadratic residue character of $F_y$.

For clarity about the primes dividing $B$, let $l$ be a divisor of the absolute norm. It is prime to $Q$, since the cyclotomic value divides $U_N$ and $U_N\equiv P^{N-1}\pmod l$ for $l\mid Q$. Modulo any prime above $l$ the root ratio has exact order $N/l^{v_l(N)}$, by reduction of the cyclotomic polynomial. This order divides $l-1$ or $l+1$ by Frobenius, including the coincident-root case. If $l\nmid N$, it is therefore a primitive prime, occurring only in the last cyclotomic factor of $U_N$. Its valuation in that factor is even at a failure. There is just one prime above $l$ dividing $B$, of residue degree one. Indeed $v$ is invertible modulo $l$ and $\xi=-b/v$ in the residue field. Here we use the standard identity $\mathcal O_K=\mathbb Z[\xi]$, or equivalently the integral power basis of the real cyclotomic field. Thus this ideal contributes nothing.

If $l\mid N$, the order bound shows that $l$ must be in $A$ once $M$ is large. If two or more primes are active, every such order bound fails eventually. If only $p$ is active then $l=p$ is the only possibility. In that case reduction of $\zeta$ in characteristic $p$ has order dividing $D$, so $F_y$ depends only on $y\bmod D$ and is unchanged by negation. Together with the reference calculation, Hilbert reciprocity proves the assertion about (1).

## 2. A Fourier lemma for step functions

We use the following independent lemma. Keep $m=D M$ as above. Let $g$ be an even step function of period one valued in $\mathbb F_2$ with finitely many jumps, one of which differs from every other jump by no rational number of odd denominator modulo 1. Isolated assigned values do not matter for the argument. Put $G=(\mathbb Z/m)^\times/\{\pm1\}$ and
$$
L=\prod_{p\in A}p^{e_p-1},\qquad
R_M=\prod_{p\in A}(1+p(\mathbb Z/p^{e_p}\mathbb Z)).
$$
The latter means the product of the principal unit groups modulo $p^{e_p}$, a cyclic group of order $L$. Project $G$ onto $R_M$ by forgetting $D$ and quotienting the Teichmüller roots of unity at each active prime. For every character $\chi:R_M\to\overline{\mathbb F}_2^\times$ of exact order $L$ we claim that eventually
$$
\sum_{j\in G} g(j/m)\chi(j)\ne0. \tag{2}
$$

Suppose instead there are infinitely many vanishing sums. Take $h$ a common multiple of the $p-1$, $c_p=v_p(2^h-1)$ and $B_0=\prod_{p\in A}p^{c_p}$. We work so far out that $e_p>2c_p+1$ for all $p$. By lifting the exponent at odd primes, powers of $2^h$ modulo $L$ are exactly the units congruent to $1\bmod B_0$. In fact the order modulo each $p^{e_p-1}$ is $p^{e_p-1-c_p}$ and these orders are pairwise coprime.

Frobenius makes (2) vanish also at every $\chi^{1+B_0 k}$. Fourier inversion on the odd-order quotient by the kernel of $\chi^{B_0}$ now shows that on each coset of that kernel the sum of $g(j/m)\chi(j)$ is zero. This includes the entire fiber of the projection onto $R_M$. The kernel in $R_M$ is generated by the class $u=1+M/B_0$ modulo $M$, of order $B_0$, since
$$u^l\equiv1+l M/B_0\pmod M.$$
Use its lift equal to 1 modulo $D$. Pass to a subsequence on which $\chi(u)=\lambda$ is fixed, a primitive $B_0$-th root in $\overline{\mathbb F}_2$.

For each active $p$ take the $(p-1)$ roots of unity in $\mathbb Z_p$. Let $T$ be fixed representatives of the product of these sets modulo simultaneous negation. Write $t_e$ for the simultaneous reduction of $t\in T$ modulo $M$. The reduction of $t_e$ modulo $B_0$ is independent of the exponents. For each $y\equiv1\bmod B_0$ modulo $M$ one coset in the previous inversion has representatives
$$
j=D t_e y u^l + M v\pmod m,\quad t\in T,\quad 0\le l<B_0,\quad v\in(\mathbb Z/D)^\times.
$$
For $D=1$ use $v=0$. The factor $D$ in the first term just shifts the projected coset by the class of $D$ at the active primes. The expression gives each representative modulo signs exactly once, by the Chinese remainder theorem and the direct product splitting into roots of unity and principal units. Removing the common character factor gives
$$
\sum_{t\in T} Z_t(t_e y/M)=0,\qquad
Z_t(x)=\sum_{l,v}\lambda^l g\left(x+\frac{t_e l}{B_0}+\frac vD\right). \tag{3}
$$
The functions $Z_t$ are fixed along the subsequence. Each has a genuine jump. Indeed the shifts for a fixed $t$ are distinct modulo one by coprimality of $D,B_0$, with odd denominators. A translated copy of the isolated jump in the hypothesis cannot coincide with a jump of any other summand. Its coefficient $\lambda^l$ is nonzero. This deals in particular with all extra small primes in $D$.

## 3. The limiting torus

The points $(t_e y/M)_{t\in T}$ for uniformly chosen $y\equiv1\bmod B_0$ converge in distribution on the real torus $(\mathbb R/\mathbb Z)^T$ to Haar probability measure on the closed subgroup with annihilator
$$
\mathcal L=\left\{(a_t)\in\mathbb Z^T:\ \sum_t a_t t_p=0\text{ in }\mathbb Z_p\text{ for every active }p\right\}.
$$
Here $t_p$ denotes the component of $t$ at $p$. To check the claim, average any ordinary complex exponential of integer frequency $a$. The result is zero unless $M/B_0$ divides $\sum a_t t_e$. If $a\notin\mathcal L$ this eventually fails at a fixed active prime. If $a\in\mathcal L$, already $M$ divides the sum and the average is 1. Trigonometric approximation proves convergence.

Each single coordinate is uniform and each pair of distinct coordinates is independent under the limiting measure. A nonzero relation on two coordinates would force their root-of-unity ratio at each prime to be the same rational number. A rational root of unity is $\pm1$, which the choice of distinct representatives forbids.

Equation (3) cannot hold. The discontinuities have Haar measure zero, so (3) would hold almost everywhere on the limiting subgroup. Fix a coordinate and one of its genuine jumps. The fiber at that jump contains a point with no other coordinate at a discontinuity, since the projection on each pair is surjective and the translated Haar measure on this fiber projects uniformly to every other coordinate. The chosen coordinate projects openly onto the circle, as any surjective continuous homomorphism from a compact group does. Hence in a neighborhood of the point, the other terms stay constant while the chosen term takes two different values on two open sets, each of positive Haar measure. This contradicts (3) and proves (2).

## 4. Conclusion

Apply (2) to $f$ and $H$. The two irrational jumps of $f$ differ by an irrational number, and the others are rational. The two jumps of $H$ differ by $1/2$. Both satisfy the lemma. Taking the Fourier coefficient of (1) at a character $\chi$ of exact order $L$ gives the product of the coefficient for $f$ at $\chi^{-1}$ and the coefficient for $H$ at $\chi$. Each is nonzero by (2). The left side has zero coefficient since $C$ depends only on $y\bmod D$ and the sum of $\chi$ over the embedded principal unit group is zero. This is the required contradiction.

Finally if $Q\equiv2\bmod4$, keep one active prime $p$ fixed and sample every $p$-th term. The sampled Lucas sequence $U_{pj}/U_p$ has parameters $P'=V_p$, $Q'=Q^p$, with $4\mid Q'$. These parameters are coprime since $V_p\equiv P^p$ at primes dividing $Q$. The new discriminant is $\Delta U_p^2<0$, and nondegeneracy persists. A primitive odd-multiplicity prime at $N/p$ for this sequence avoids $U_p$ and $\Delta$. Its rank $r$ in the original sequence satisfies $r/\gcd(r,p)=N/p$. Because $p^2\mid N$, necessarily $r=N$. Its exponent is unchanged, completing the proof.

## 5. Equivalent route through the integral matrix comparison

In the notation of the Lean package, the needed arithmetic statement can instead be obtained from the already established matrix comparison. Use $A,B'$ for the two real value functions of the Lucas element and reference, $w$ for the common power-basis weights and $F$ for the test unit. The scalar identity behind the final phase calculation holds for either sign of $A$. Writing $n(x)=[x<0]$, the left side below is given modulo four.
$$
n(w A F)-n(w A)-n(w B' F)+n(w B')
\equiv 2(n(A)+n(B'))n(F)\pmod 4.
$$
Indeed for $F>0$ both differences vanish. For $F<0$ they equal $1-2n(wA)$ and $1-2n(wB')$, respectively. Thus the same argument as in GlobalQR.ratio and PhaseLaw.compare_waves gives the discrepancy bit used in (1). The test polynomial is the trace $V_{|y|}(X,1)$ in the minus convention, which gives $F_y$. Its determinant is a unit, since the product of $\zeta^j+\zeta^{-j}$ over primitive roots is one by permutation under doubling and by the odd-order unit identity. The reference with slope zero and constant one gives a unimodular matrix, so the determinant coprimality and congruence conditions are automatic. At the nonunit reference, the trace evaluates at $-1$ as above. At a possible old prime $p$, evaluating the trace uses a root $t$ of $b+vt=0$ modulo $p$. It is $\gamma+\gamma^{-1}$ with $\gamma$ reduced as in Section 1 and of order dividing $D$ by the order test. Its contribution therefore again depends only on $y\bmod D$. This approach avoids a ring-of-integers identification.

## 6. Arithmetic diagnostic for the Fourier lemma

Run `python3 verify.py` with Python 3.10 or later. The resulting `checks.txt` lists the degree of the gcd of the projected step polynomial with the cyclotomic polynomial of order $L$ over $\mathbb F_2$. The polynomial is formed by summing the sign bit times $X^k$ over representatives, with the exponent recording their principal unit projections. This gcd degree counts *all* vanishing full-order coefficients because $L$ is odd. The test uses five fixed step functions built from the rational quarter arc and an irrational arc with endpoint $\sqrt{2}/5$. It includes one- and two-prime towers and a range of fixed cofactors. The positive degrees in the smaller cases illustrate why the statement is eventual. The program does not check the arithmetic reduction or prove the limiting argument.
