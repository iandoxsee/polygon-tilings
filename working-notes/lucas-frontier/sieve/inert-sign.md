# Recovering the signed norm at an inert index prime

**Proof draft for independent review.** Let $P\ge4$ be even and prime to 3, $Q=3$, $\Delta=P^2-12$, and $a>b>0$ the roots of $X^2-PX+3$. Use $U_0=0,U_1=1,U_{k+2}=PU_{k+1}-3U_k$. Take $n$ odd, prime to 3, with at least two distinct prime factors. Write $C_k=\Phi_k(a,b)$ for the homogeneous cyclotomic value.

A witness is a prime outside $\Delta$ first dividing $U$ at $n$ to odd order. At a failure of the witness condition, [the return argument](return-rank.md) gives $C_n=y^2$ with $y>0$ and all prime divisors of $y$ odd, prime to $3n\Delta$, and of exact order $n$ for $a/b$. We need only these hypotheses for the following test.

For every $\ell\mid n$ inert in $K=\mathbb Q(\sqrt3)$, that is $\ell\equiv5,7\bmod12$, let $h=n/\ell^{v_\ell(n)}$. Then
$$
       \boxed{\left(\frac{C_h}{\ell}\right)
         =\left(\frac y3\right)\left(\frac{\Delta}{y}\right).}       \tag{1}
$$
The rightmost symbol is Jacobi. In particular different answers at two inert primes contradict failure, **without any height hypothesis**. With $P=8$ even one inert prime determines the sign of $y$ modulo three.

![Two index primes give incompatible answers for one sign](inert-sign.svg)

## 1. A square whose root can have either norm sign

For odd $k>1$ let $j_k=\varphi(k)/2$ and define
$$
 \Phi_k(Z)=Z^{j_k}\psi_k(Z+Z^{-1}),\qquad
 D_k=(\sqrt3)^{j_k}\psi_k(P/\sqrt3).
$$
Reciprocity gives a monic integral polynomial $\psi_k$, so $D_k$ is integral in $K$. With $W=a/\sqrt3$ we have $W+W^{-1}=P/\sqrt3$ and
$$
 D_k\bar D_k=3^{j_k}W^{-2j_k}\Phi_k(W)\Phi_k(-W)
             = b^{2j_k}\Phi_k(a/b)=C_k.
$$
The signs from $(-\sqrt3)^{j_k}$ and $(-W)^{-j_k}$ cancel, including for odd $j_k$. This matters when $k=h$ is a prime power.

No prime over a divisor of $y$ divides both $D_n$ and its conjugate. Otherwise $W$ and $-W$ would both reduce to $n$th roots of unity in a residue extension of odd characteristic, impossible for odd $n$. Hence $(D_n)$ is a square ideal. The [quadratic descent](QuadraticLift.lean) gives $D_n=Xz^2$ with $X$ rational. Outside 2 and 3, $X$ has even valuations by unramifiedness. It is positive since $W>1$ and $D_n>0$. Absorbing rational squares and then 3, a square in $K$, leaves $X=1$ or 2. We make **no** assumption on how this rescaling affects the norm sign.

In $\mathbb Z[\sqrt3]$ we have $D_n\equiv1\bmod2$. Indeed $j_n$ is even, $P$ is even and $\psi_n(0)=\pm1$ by evaluating $\Phi_n(i)$, whose squared modulus is $\Phi_n(-1)=1$. At two, $\pi=1+\sqrt3$ has norm $-2$, so it is a uniformizer. If $X=2$, then $\pi z$ is a local unit. Every unit squares to 1 modulo 2 in $\mathbb F_2[x]/((x+1)^2)$, whereas $\pi^2/2=2+\sqrt3\not\equiv1\bmod2$. This contradicts $D_n=(\pi z)^2/(\pi^2/2)$.

Thus $D_n=R^2$ for an algebraic integer $R\in K$. Write $N(R)=\varepsilon y$, $\varepsilon\in\{1,-1\}$. At the ramified prime over 3 the unit $R$ has conjugate with the same residue, so $N(R)\equiv1\bmod3$. This gives $\varepsilon=(y/3)$. The point is to **measure** $\varepsilon$ elsewhere.

## 2. Reading the sign at a divisor of the index

Write $n=\ell^v h$, $v\ge1$, $\ell\nmid h$. Reduction of $\Phi_n(Z)=\Phi_h(Z^{\ell^v})/\Phi_h(Z^{\ell^{v-1}})$ as a polynomial gives $\Phi_n\equiv\Phi_h^{\varphi(\ell^v)}$ modulo $\ell$. Passing to the trace variable gives
$$
             D_n\equiv D_h^{\varphi(\ell^v)}\pmod\ell.
$$
Indeed $j_n=j_h\varphi(\ell^v)$, and substitution of $Z+Z^{-1}$ into polynomials is injective by the highest power of $Z$. No cancellation of a vanishing evaluated denominator is needed.

At an inert prime $\ell$ conjugation is Frobenius. Since $\ell\nmid y$, both $D_n$ and $D_h$ are units there. In $\mathbb F_{\ell^2}$,
$$
 N(R)\equiv R^{\ell+1}=D_n^{(\ell+1)/2}
  = D_h^{\ell^{v-1}(\ell^2-1)/2}
  = (C_h/\ell).
$$
The last equality uses $D_h^{\ell+1}=C_h$ in the residue field and the oddness of $\ell^{v-1}$. On the other hand every prime $\lambda\mid y$ satisfies $\lambda\equiv(\Delta/\lambda)\bmod n$ by exact order, so $y\equiv(\Delta/y)\bmod n$. Comparing the two expressions modulo $\ell$ proves (1), since the two signs are distinct there.

**Relation to earlier work.** For the family at $P=10$ below and its extension in §4, [the earlier prime-block test](three-anchors.md#2-a-character-at-every-prime-dividing-the-odd-conductor) already gives the contradiction at 17 alone. Indeed the cofactor has at least two odd primes, so its symbol must be positive. The calculation here gives an alternative derivation and an explicit evaluation for a family of indices. We do not count it as an improvement on that general test.

## 3. Two applications

**For $P=8$**, $(\Delta/y)=(y/13)=1$. Indeed $C_n\equiv4^{\varphi(n)}\bmod13$ at the repeated root, since $\Phi_n(1)=1$. Both signs of $4^{j_n}$ are squares there. For $\ell=5,29$ we have $P^2/3-2\equiv1,0$ respectively modulo $\ell$. Hence
$$
 C_h=3^{j_h}\psi_h(P^2/3-2),\qquad (C_h/\ell)=(-1)^{j_h}.
$$
Here $\psi_h(0),\psi_h(1)=\pm1$ by evaluation at a fourth or sixth root of unity and $(h,6)=1$. Both primes are $1\bmod4$ and inert. Therefore $y\equiv1\bmod3$ if 5 or 29 divides $n$ and the complementary $h$ has two distinct prime factors or is a power of a prime $1\bmod4$. The [whole-polynomial estimate](reciprocal.md#4-use-the-product-formula) then rules out sufficiently large failures for any fixed $t/\varphi(\operatorname{rad} n)\ge c>1/(4\log_2 a)$, $t=n/\operatorname{rad} n$, by the sign argument in [§1 here](three-sign.md#1-which-sign-do-we-need).

**For $P=10$**, take $n=5\cdot17^e q$, $e\ge1$, $q$ prime with $q\equiv13\bmod18$. Every such index has a witness. At 5 the complementary index $h=17^e q$ has even $j_h$ and $P^2/3-2\equiv-2$. Thus $C_h\equiv3^{j_h}(-1)^{j_h}\Phi_h(-1)$ is square. At 17 we have $h=5q$. In $\mathbb F_{17^2}$ the roots are interchanged by Frobenius since $\Delta\equiv3$ is nonsquare. Thus $a^{18}=b^{18}=3$. Put $k=(q-13)/18$. Using the polynomial quotient $U_{5q}/U_q=\sum_{r=0}^4 a^{rq}b^{(4-r)q}$ gives
$$
 C_{5q}=\frac{U_{5q}/U_q}{U_5}
         \equiv 3^{4k} C_{65}\pmod{17}.
$$
Here $U_5\not\equiv0$ by direct computation and $C_{65}\equiv6$ is nonsquare. Thus the two inert primes give contradictory signs. This includes squarefree $n$ at $e=1$.

**Checks.** Run `python3 audit_inert_sign.py`. The tests check the norm identities, reduction at inert primes, the dyadic congruence and the two applications. They do not establish the return theorem, the analytic estimates or an end-to-end formal proof. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, audit and writing.

## 4. Arbitrarily many prime factors, without a height bound

In fact take **any** even $P\ge4$ prime to 3 with $5\mid P$ and $P\equiv\pm10\bmod17$, still with $Q=3$. Write
$$
 n=5^a17^e k,\quad a,e\ge1,\quad (k,510)=1,\quad
 k=\prod p^{b_p}.
$$
Allow $k=1$. In the cyclic group $(\mathbb Z/18)^\times/\{\pm1\}$ put $p\equiv\pm5^{r_p}\bmod18$, $r_p\in\{0,1,2\}$. Then **every such index has a witness** if
$$
          r_p\ne0\quad(p\mid k),\qquad
          a+\sum_{p\mid k}(b_p+1)r_p\not\equiv2\pmod3.       \tag{2}
$$
There is no upper bound on the number of primes or their exponents. For example all $n=85k$ with $k$ squarefree and composed of primes $13\bmod18$ work when the number of those primes is $0$ or $1\bmod3$. Dirichlet's theorem supplies arbitrarily many choices.

At 5 the sign is positive as before since $17^e\mid h$ makes $j_h$ even. At 17 consider
$$
                  T(d)=U_{5d}/U_d,\qquad (d,6)=1 .
$$
The denominator is nonzero modulo 17. For $P\equiv10$, the identity $U_{d+18}=3U_d$ there reduces this to six cases. Negating $P$ preserves odd terms. The following table uses the recurrence directly.

| $d$ | 1 | 5 | 7 | 11 | 13 | 17 |
|---|---|---|---|---|---|---|
| $U_d\bmod17$ | 1 | 14 | 1 | 9 | 12 | 16 |
| $T(d)\bmod17$ | 14 | 16 | 14 | 3 | 16 | 14 |
| $(T(d)/17)$ | − | + | − | − | + | − |

Since $T(d+18)=3^4 T(d)$ modulo 17, the sign is positive exactly at class $r_d=1$. By Möbius inversion
$$
 C_{5^a k}=\prod_{d\mid\operatorname{rad}(k)}
            T(5^{a-1}k/d)^{\mu(d)} .
$$
For $k=1$ the table immediately gives sign negative under (2). Otherwise the number of factors is even, so the negative sign occurs exactly when the number of positive entries is odd. Their parity is the coefficient of $X$ in
$$
 X^{a-1+\sum b_p r_p}\prod_{p\mid k}(1+X^{-r_p})
    \quad\text{in }\mathbb F_2[X]/(X^3-1).
$$
For $r=1,2$ we have $1+X^{-r}=X^r(X+X^2)$, and $X+X^2$ is idempotent. The coefficient is one precisely when $a-1+\sum(b_p+1)r_p\ne1$ modulo three. This is (2). Thus 17 gives the opposite answer to 5 in (1).

This establishes a sufficient condition. A zero residue $r_p$ or equality in the excluded congruence makes these two tests agree and does not imply failure. Run `python3 audit_sign_family.py` for a separate check by direct modular recurrence and divisor products.

## 5. A common test for other coefficients and both parities

Here is the part of the method which does not need $Q=3$. Take any coprime nonzero $P,Q$ with $\Delta=P^2-4Q>0$. Let $s$ be odd with at least two distinct prime factors. For sign $\sigma=1$ set $n=s$ and for $\sigma=-1$ set $n=2s$. Define
$$
  B=\begin{cases}Q&\sigma=1,\\-Q\Delta&\sigma=-1,\end{cases}
  \qquad K=\mathbb Q(\sqrt B).
$$
Require $B$ nonsquare. Write $C_{\sigma,h}$ for $C_h$ or $C_{2h}$ respectively. At a failure there are a single sign $c$ and a single signed squarefree integer $X$ supported on primes dividing $2B$ such that **simultaneously** for every prime $\ell\mid s$ with $\ell\nmid 2B$ inert in $K$,
$$
   \left(\frac{C_{\sigma,h}}{\ell}\right)
   \left(\frac{-\sigma}{\ell}\right)^{j_h}
     = c\left(\frac{X}{\ell}\right),
  \qquad h=s/\ell^{v_\ell(s)},\quad j_h=\varphi(h)/2.              \tag{3}
$$
Thus the list of possibilities is bounded in terms of the sequence alone. In particular any two such primes in the same class modulo $8\operatorname{rad}(|B|)$ must give the same left side by quadratic reciprocity. More generally one can test the whole list by binary linear algebra. The sharper calculation at three above constrains $X$ further.

**Proof.** Take $w^2=\sigma a/b$ and $T=w+w^{-1}$. Then $T^2=P^2/Q$ or $-\Delta/Q$, respectively, so $T$ generates $K$ and its conjugate is $-T$. Drop the scaling in §1 and put $A_h=\psi_h(T)$. We have
$$
             N A_h=(-1)^{j_h}w^{-2j_h}\Phi_h(w^2)
                    =(-\sigma Q)^{-j_h} C_{\sigma,h}.
$$
The return theorem gives $C_n=y^2$ with precisely the primitive-factor conditions used in §2. Since $j_s$ is even, $N A_s=(y/Q^{j_s/2})^2$. The same quadratic descent gives $A_s=Xz^2$. Outside $2B$ there are no denominators, all primes are unramified and $A_s,\bar A_s$ have no common prime divisor since $w,-w$ cannot both reduce to $s$th roots. Thus the ideal exponents there are even and $X$ can be chosen as stated.

For some sign $\varepsilon$ we have $X N z=\varepsilon y/Q^{j_s/2}$. At any inert prime in (3), $A_s\equiv A_h^{\varphi(\ell^{v_\ell(s)})}$ as in §2. Applying Frobenius gives
$$
  X N z\equiv X^{(1-\ell)/2} A_s^{(\ell+1)/2}
       \equiv (X/\ell)(N A_h/\ell) \pmod\ell .
$$
All quantities here are units since $\ell\nmid yQX$. Multiply by $Q^{j_s/2}$, whose residue is $(Q/\ell)^{j_h}$. This cancels the factor from $Q$ in $N A_h$. As $y\equiv(\Delta/y)\bmod\ell$ we obtain (3) with $c=\varepsilon(\Delta/y)$.

This argument requires the positive primitive square supplied by the return theorem. For nonreal roots it gives the same **conditional** test if $C_n=y^2>0$ with the specified primitive factors. A negative cyclotomic value or a returning prime times a square is outside this deduction. When no eligible inert primes occur the test gives no information.

[InertSign.lean](InertSign.lean) verifies the Frobenius calculation and the two integer sign implications given their reduction and norm hypotheses. See the [axiom log](inert-lean.txt). For the scaled version in §5 use $D=Q^{j_s/2}A_s$, an algebraic integer since $QT^2$ is integral and $j_s$ even. Then $N D=y^2$, so the squarefree multiplier for this scaled version can be supported just on ramified primes by coprimality of the conjugates. At primes dividing $Q$ this follows since $y$ is a unit there. The support statement concerns the multiplier after rescaling.
