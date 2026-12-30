# Comparing both signs before the quadratic norm

**Proof draft.** We complete the case with $8\nmid n$ in [the common reduction](third-power.md). Start with odd $n$. The changes for even $n$ are in §4.

## 1. Two nonzero comparisons at the prime

Keep the notation and reduction of those notes, writing $a,b$ for the characteristic roots, $\Delta=P^2-4Q<0$, $m=\operatorname{rad}(n)=kq$, $t=n/m$, $G=\mathbb F_q^\times/\{\pm1\}$. We have $q\equiv-1\pmod{24}$, $3\nmid t$, and we choose an odd $p\mid k$ with $p\mid t$, so $p>3$. Let $\chi$ denote evaluation on the unique surviving component $V$. Write $f_j^+$ for the original-angle row $f_j$ from sampled roots $a^j,b^j$, and $f_j^-$ for the companion row. Up to constants these are the signs of
$$
  \frac{a^{2j}+b^{2j}\mp Q^j\eta_i}{1\pm c_j\eta_i},
  \qquad c_j=\pm1,\quad c_j\equiv Q^j\pmod4 .
$$
The cross-index identity applies to both when $jq\mid t$, since at companion divisors $(b/a)^{jq}=-1$ on reduction. Also
$$
 f_j^++f_j^-= h_2^{-1} f_{2j}^+
$$
up to a constant by multiplying the two expressions. Thus the [second conductor equality](second-conductor.md) at $j=1,2$ gives
$$
 \chi(f_p^\pm)=\chi(h_p)\chi(f_1^\pm).
$$

Both $\chi(f_1^\pm)$ are nonzero. Indeed their intervals have fixed irrational endpoints and a reference at one third or one sixth. By [the prime sign comparison](prime-signs.md), each has nonconstant overlap with some translated sine unit ($E_3,E_5,E_9$ suffice). Thus $f_1^\pm R_u^* I\ne0$ for some such unit $u$. Any detected component gives squares by [the half-ideal and unit argument](one-character.md#2-the-half-ideal-and-the-unit), which uses only the nonvanishing of $R_u^*$ and positivity. By the uniqueness proved in [the common reduction](third-power.md), this component must be $V$.

## 2. Keep the two factors separate

Let $M=\mathbb Q(\zeta_q,\sqrt\Delta)^+$, $L=\mathbb Q(\zeta_q)^+$. For large $q$ the quadratic field is disjoint from the cyclotomic field by ramification. The Galois group of $M$ identifies with $\mathbb F_q^\times$ by acting on $\zeta=\zeta_q$ and fixing the roots $a,b$. It is the product of the squares (identified with $G$) and inversion $\tau$ over $L$.

With $z=(b/a)^t$ define
$$
 B_i(X)=\zeta^{-i\varphi(k)/2}\prod_{\operatorname{ord}(\xi)=k}(1-\zeta^i\xi X),\qquad
 B_i=a^{t\varphi(k)}B_i(z).
$$
The evaluated $B_i$ are in $M$ by reciprocity and complex conjugation, and $B_i B_{-i}=D_i$ in the original-angle notation. The values $B_i(\pm1)$ are real units in $L$: no reduction of $\pm\zeta^i$ can be the reduction of a primitive $k$th root as $k$ contains an odd prime other than $q$. Away from $q$, the $B_i$ have disjoint support by their distinct $q$-components, and every valuation is even by the return reduction. At $q$ all conjugates have equal valuations since $q$ is totally ramified in $M$ (the cyclotomic inertia acts on the full unit group). At two they are units, since the reduced ratio has order dividing three.

Let
$$
 W_{r,i}=a^r\zeta^{-i/2}-b^r\zeta^{i/2},\qquad
 X_{r,i}=a^r\zeta^{-i/2}+b^r\zeta^{i/2},
$$
with halves interpreted modulo $q$. For $\sigma=\pm1$ congruent to $p\bmod6$ use the two elements of $M$
$$
 Z^+=W_{p,\sigma}/W_{1,1},\qquad Z^-=X_{p,\sigma}/X_{1,1}.
$$
Here each $W$ is negated by complex conjugation and each $X$ is fixed. Both quotients are congruent to a rational odd unit modulo four. Indeed $x=b/a$ has order three modulo two and $x^6\equiv1\bmod4$. If $\sigma=1$ the numerators reduce to $a^{p-1}$ times the respective denominators. If $\sigma=-1$ the scalars are $-a^p/b$ and $a^p/b$. Each scalar agrees modulo four with its conjugate in $\mathbb Q(a)$ and is therefore rational modulo four since two is unramified there. All denominators are dyadic units. Multiply each quotient by a rational sign to make it $1\bmod4$.

## 3. Two incompatibilities at one character

For odd $n$, at any odd divisor of either entry of $Z^+$ one has $z=1$ on reduction, since $(b/a)^{pq}=1$ and $pq\mid t$. For $Z^-$ one has $z=-1$, since $q,p,t$ are odd and $(b/a)^{rq}=-1$ there for $r=1$ or $p$. These primes avoid $Q$ by coprimality. Pair $Z^\pm$ by Hilbert reciprocity with each ratio of conjugates under $G$ of
$$
                          B_1/B_1(\pm1).
$$
At odd places in the support of $Z^\pm$, the second entry reduces to one. Elsewhere at odd places even valuations suffice. At two the first entry is unramified and the second a unit. Thus the sign rows $A^\pm$ of $Z^\pm$ and $Y^\pm$ of $B_1/B_1(\pm1)$ satisfy
$$
                A^\pm (Y^\pm)^*(1+g)=0
$$
in the binary group algebra of $G\times\langle\tau\rangle$, for a generator $g$ of $G$. Indeed the coefficient at $v^{-1}$ in $A Y^*$ is $\sum_i A(i)Y(iv)$ and the comparison uses all translates of the ratios.

Projecting $A^\pm$ by $\tau\mapsto1$ takes the signatures of the relative norms. The norms of the quotients are ratios of the two displayed numerators of §1 at $p$ and $1$, with the $\sigma$ sign immaterial since $\eta_\sigma=\eta_1$. The reference factors cancel because $c_p=c_1$. Thus the projections on $V$ are $(1+\chi(h_p))\chi(f_1^\pm)\ne0$ by §1 and [the inverse-component test](inverse-orbit.md#3-what-every-surviving-cube-full-failure-would-require). Both $A^\pm$ are therefore units in $V[\tau]/(1+\tau)^2$. Both $(Y^\pm)^*$ vanish there.

Subtracting shows that the reversed sign row of $B_1(1)B_1(-1)$ vanishes on $V$ in the smaller field $L$: an element of $L$ repeats its sign row on both sheets, multiplication by $1+\tau$ of a scalar row, which is injective on scalars. Yet
$$
 B_1(1)B_1(-1)=\zeta^{-\varphi(k)}\Phi_k(\zeta^2)
$$
since $k>1$ is odd. The reversed sine row of this unit is nonzero at $\chi$. To see this, use $\Phi_k(X)=\prod_{e\mid k}(1-X^e)^{\mu(k/e)}$ with the centering powers, and take odd lifts of $e$ modulo $q$. If $R_e$ denotes the sine row, then
$$
 (1+h_3)R_e^*=(1+h_e)R_3^*
$$
by multiplying the sine units in both orders. Thus multiplying the reversed row of the displayed unit by $1+h_3$ yields
$$
                   h_2\prod_{p'\mid k}(1+h_{p'}) R_3^*
$$
up to a constant vector. Every factor survives on $V$. This contradiction proves the odd case.

## 4. Two or four dividing the index

For $2\parallel n$ or $4\parallel n$, write $k=2k_0$ with $k_0>1$ odd. Put $r=2^{v_2(t)}$, so $r=1$ or 2. Use the indices $r,pr$ in place of $1,p$ in both quotients. In §1 the second conductor equality applies at $r,2r$, and the two fixed angles for the roots $a^r,b^r$ are still separated from their references for large $q$. At the dyadic step replace $a,b,x$ by their $r$th powers. At the two supports $t/(pqr)$ is odd, which gives the same two endpoints. At $q$ the endpoint factors are still units because $k_0>1$. Since $\Phi_{2k_0}(X)=\Phi_{k_0}(-X)$ the final identity becomes
$$
 B_1(1)B_1(-1)=\zeta^{-\varphi(k_0)}\Phi_{k_0}(\zeta^2).
$$
The product of differences runs only over primes of $k_0$. The factor $h_2$ is itself a unit regardless of the order of its image. This proves the remaining two cases.

Paper argument pending review. Ian Doxsee used Astra 6.3 extensively.

The [Lean proof](OddPhase.lean) derives the companion relation and contradiction in the projected binary algebra. Its inputs include the pairing and projected sign identities, the second-conductor relation, and the nonvanishing conditions. See the [axiom log](odd-phase-lean.txt).
