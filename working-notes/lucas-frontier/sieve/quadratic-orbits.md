# A quadratic field even when the index prime grows

**Proof draft for independent review.** Let $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$, with fixed coprime nonzero integers $P,Q$ and $\Delta=P^2-4Q>0$. At a failure no prime outside $\Delta$ first divides $U$ at this index with odd valuation. Put $m=\operatorname{rad}(n)$ and $t=n/m$.

**Main claim.** Every sufficiently large $n$ with **at least two distinct odd prime factors** and $2t\ge\varphi(m)$ has a witness whenever any one of these holds.

* $3\mid n$ or $4\mid n$.
* Some prime $p\mid n$ satisfies $p\equiv7\bmod12$ and $(13/p)=1$, using the Legendre symbol. For example $p=43$ works. The prime may grow with $n$, with any exponent and any number of other primes.

The [factor-three proof](three-sign.md) gave the first condition for $3\mid n$. Our [previous estimate](sparse-products.md#5-the-test-at-half-the-previous-threshold) left just three pairs without that condition. The new tests give the following **necessary** conditions for failures beyond a sequence-dependent threshold in this height range **with at least two distinct odd prime factors**, after replacing $P$ by $|P|$.

| Pair | Required parity | Odd primes excluded from the index |
|---|---|---|
| $(8,3)$ | Odd | 3 and every prime $7\bmod12$ |
| $(8,-3)$ | Twice odd | 3 and every prime $7\bmod12$ |
| $(10,3)$ | Odd | 3 and every prime $7\bmod12$ with $(13/p)=1$ |

This is a pointwise restriction. Even within these rows no infinite set of failures is known. For example the argument says nothing conclusive about unbounded odd indices with all prime factors $1\bmod12$ in the last row. It leaves the substantially lower height of growing squarefree indices untreated.

![Grouping primitive roots by quadratic residues and reducing a possible failure to a rational factor](quadratic-orbits.svg)

## 1. Why the field can stay small

Suppose failures persist for one of the three pairs. We may assume $3\nmid n$ and that $n$ has at least two distinct odd prime factors. The restriction on odd factors leaves just one additional shape to examine at the half threshold, namely $2^e p$ with $p$ an odd prime. Indeed $2^e p^a$ with $a\ge2$ satisfies the older [threshold one](squareful-real.md), and powers of two have fixed support. Both $e$ and $p$ can grow in the remaining shape.

Write $a>b$ for the roots, with $a>|b|$, and $W=\log_2 a$. At a mixed odd support, the [return theorem](return-rank.md) gives
$$
          \Phi_n(a,b)=y^2,\quad y>0,
          \qquad\lambda\mid y\ \Longrightarrow\
          \lambda\equiv(\Delta/\lambda)\pmod n
$$
for each prime $\lambda$, by exact order $n$. These primes are odd and prime to $nQ\Delta$. This also holds with a single odd prime factor when $4\mid n$, by the same theorem. As in [the sign argument](three-sign.md#1-which-sign-do-we-need), it suffices to prove $y\equiv1\bmod3$. Indeed $\varphi(n)/2$ is even, all finite branch signs then match, and $tW/\varphi(m)\ge W/2>1/4$ contradicts the whole-polynomial comparison.

For an odd prime $p\equiv3\bmod4$ dividing $n$, put
$$
 n=2^e p^f s,\quad (s,2p)=1,\quad s>1,\quad
 l=2^{\max(e-1,0)}p^{f-1},\quad
 w=(-1)^{[e>0]}(b/a)^l,\quad j=\varphi(s)/2 .
$$
Use $p>3$, $\zeta=\exp(2\pi i/p)$ and $\Phi_s(X)=X^j\psi_s(X+X^{-1})$. Take the group $H$ of nonzero squares modulo $p$ and set
$$
           D=\prod_{i\in H} 3^{lj}\psi_s(w\zeta^i+(w\zeta^i)^{-1}).
$$
Each factor is integral since $ab=\pm3$. Complex conjugation exchanges the two cosets of $H$. The product is fixed by $H$ and also by simultaneously exchanging the roots and inverting $\zeta$. By the quadratic Gauss sum it lies in $K=\mathbb Q(\sqrt{-p\Delta})$. Indeed the real root field and the cyclotomic field are disjoint, since the latter's only quadratic subfield is imaginary. Multiplying over both cosets gives
$$
 D\bar D=3^{lj(p-1)} w^{-j(p-1)}\Phi_{ps}(w)=\Phi_n(a,b).
$$
Here $\sum_{i=1}^{p-1}i\equiv0\bmod p$ and the product over the primitive $s$-th roots and nontrivial $p$-th roots parametrizes precisely the primitive $ps$-th roots. This works with repeated primes in $s$.

## 2. The rational factor

No prime over a divisor of $y$ divides both conjugates. Otherwise two arguments $w\zeta^i,w\zeta^{i'}$ from opposite cosets would become $s$-th roots after reduction. Their quotient still has order $p$, impossible. Thus $(D)$ is a square ideal. The [quadratic descent](QuadraticLift.lean) applied to $D\bar D=y^2$ gives, after allowing rescaling by squares,
$$
            D=Xz^2,\qquad X\in\mathbb Q^\times,\qquad
            y=|X|N_{K/\mathbb Q}z.
$$
Outside ramified primes $X$ has even valuations. Remove rational squares, and remove $p$ if present by multiplying by the squarefree radicand, which is a square in $K$. If $p$ already divides the squarefree part of $\Delta$, it disappears from the radicand and is unramified. Thus **the rational factors to test are bounded independently of the index prime**. For general real coefficients with the same construction, replace $3$ by $|Q|$ in the definition of $D$. The same proof bounds $|X|$ by a squarefree divisor of $2\Delta$ whenever $p>3$, $p\equiv3\bmod4$, and the above square and primitive-factor conditions hold. The local tests below are more specific.

Now take $p\equiv7\bmod12$. Three is inert since the discriminants of the sequences are $1\bmod3$ and $-p\equiv-1\bmod3$. Also $3\nmid X$. At a place above three, exactly one of $a,b$ is a unit. The leading term in each scaled trace polynomial reduces to $(\pm\zeta^{\pm i})^j$, with signs independent of $i$. All lower terms vanish. The sum of $H$ is zero modulo $p$ since $|H|>1$. Thus $D\equiv\pm1$ and $z^2\equiv\pm1$ in $\mathbb F_9$. In particular $N z\equiv z^4=1\bmod3$. It remains to show $|X|\equiv1\bmod3$.

* For $(8,3)$ the radicand is $-13p\equiv1\bmod4$, so $|X|$ divides 13.
* For $(8,-3)$ the radicand is $-19p$ or $-1$ if $p=19$. Thus $|X|$ divides 38. It is odd by the test below.
* For $(10,3)$ the radicand is $-22p$. Thus $|X|$ divides 22. We will remove 2 and 11 at thirteen when $(13/p)=1$.

**Dyadic test.** For $(8,-3)$ we have $D\equiv1\bmod2$. Indeed $w\equiv1$ since $a,b$ are units equal modulo two. At $w=1$ the product of the unscaled trace polynomials over $H$ is unchanged by inversion and its square equals $\Phi_{ps}(1)=1$. Let $K=\mathbb Q(\sqrt{-d})$ with $d$ squarefree and $d\equiv1\bmod4$. The element $\pi=1+\sqrt{-d}$ is a dyadic uniformizer, and $\pi^2/2\equiv\sqrt{-d}\ne1\bmod2$. All units square to one modulo two, as seen in the ring $\mathbb F_2[x]/((x+1)^2)$. If $X=2u$ with $u$ odd, then $\pi z$ is a unit and $D=u(\pi z)^2/(\pi^2/2)$ cannot be one modulo two.

## 3. One test at thirteen for an unbounded prime

For $(10,3)$, take $(13/p)=1$. The roots reduce to 8 and 2 at thirteen, with ratio of order six. Thus the reduction $u$ of $w$ has order three or six because $3\nmid l$. In a residue extension put
$$
              J_B(v)=\prod_{i\in B}(1-v\zeta^i),
               \qquad B=H\ \text{or}\ -H.
$$
Both products belong to $\mathbb F_{13}$ for $v=u^{\pm1}$ because multiplication by 13 preserves each coset. Their product is $\Phi_p(v)=1$ since $p\equiv1\bmod6$. They have the same square class. Also $J_H(u^{-1})=(-u^{-1})^{|H|}J_{-H}(u)$, since the sum of $H$ is zero. Both $-1$ and $u$ are squares in $\mathbb F_{13}$. Thus all four choices have one square class.

By Möbius inversion, after omitting square factors $3^{lj|H|}u^{-j|H|}$ the reduction of $D$ is
$$
               \prod_{v\mid s} J_{vH}(u^v)^{\mu(s/v)}.
$$
Every $v$ is prime to six and $p$, so only the four choices above occur. The exponents sum to zero since $s>1$. Hence $D$ is a nonzero square at a degree-one place of $K$ over thirteen. Indeed 13 splits in the quadratic subfield of the cyclotomic field and also in the real root field. Both signs of 2 and 11 are nonsquares there. We are left with $|X|=1$ or 22. This reasoning also works when $13\mid s$ since the denominators remain units.

## 4. Using four as the conductor

Write $n=2^e s$, $e\ge2$, $s$ odd and prime to three with at least two distinct prime factors. Take $l=2^{e-2}$, $j=\varphi(s)/2$, $w=(b/a)^l$, and
$$
      T=i(w-w^{-1}),\qquad D=3^{lj}\psi_s(T),\qquad
      K=\mathbb Q(\sqrt{-\Delta}).
$$
The arguments $iw,-iw$ now give $D\bar D=\Phi_n(a,b)$ since $\Phi_s(iw)\Phi_s(-iw)=\Phi_s(-w^2)$. As before they cannot both reduce to $s$-th roots above a prime of $y$. The same descent applies. At three the residue of $D$ is $(\pm i)^j$ in the inert residue field. Since $j$ is even we get $z^4=1$ there and again need only $|X|\equiv1\bmod3$.

For $(8,3)$ and $(8,-3)$ the radicands are $-13,-19$. The first uses the dyadic test of §2, since $T\equiv0\bmod2$ and $\psi_s(0)=\pm1$ by evaluating at $i$ and using Möbius inversion. In the second field two is unramified. Thus $|X|$ divides 13 or 19 respectively.

For $(10,3)$ the radicand is $-22$, so by removing 2 using the radicand we may take $|X|=1$ or $11$. If $e\ge3$, every prime dividing $y$ is $\pm1\bmod8$. Since $z$ is a unit at two, write it locally as $x+v\sqrt{-22}$ with integral dyadic $x,v$ and $x$ odd. Its norm $x^2+22v^2$ is $1$ or $7\bmod8$. Thus $|X|=11$ is impossible.

For $e=2$, work modulo 13 where $\xi=iw$ has order twelve, since $w$ has order six. In $\mathbb F_{13}$ the nonzero elements
$$
            B_v=(\xi^v-1)\xi^{-(v-1)/2}\qquad ((v,6)=1)
$$
have quadratic characters $\chi(B_v)=\chi(B_1)(3/v)$. Indeed up to sign we need only $v=1,5,7,11\bmod12$, with relative characters $+,-,-,+$ by direct substitution of $\xi=2,6,7,11$. Now $\psi_s(T)=\prod_{v\mid s}B_v^{\mu(s/v)}$ is a square modulo 13. The constant sign cancels, and each prime in $\operatorname{rad}(s)$ is omitted from the full exponent in exactly $2^{\omega(s)-1}$ terms, an even number. Since 3 is a square this excludes both signs of 11.

The parity condition on $j$ matters. At $s=p$ with $p\equiv3\bmod4$, the same calculation at three gives $z^4=-1$ instead.

## 5. Taking a square root of the input

For $n=2s$ with $s$ odd and at least two odd primes, $Q=3$, use $w=\sqrt{-3}/a$, so $w^2=-b/a$ and $T=w+w^{-1}=\sqrt\Delta/\sqrt{-3}$. With $j=\varphi(s)/2$ even, put
$$
             D=3^{j/2}\psi_s(T),\qquad K=\mathbb Q(\sqrt{-3\Delta}).
$$
This is integral since $\sqrt{-3}T$ is integral and $j$ is even. The conjugate trace is $-T$. Thus the product with its conjugate is $3^j w^{-2j}\Phi_s(w^2)=\Phi_{2s}(a,b)$, and the arguments $w,-w$ cannot reduce simultaneously to $s$-th roots. The [same ramification calculation as for three](three-sign.md#3-which-rational-factors-can-occur) gives $|X|\mid13$ for $(8,3)$ or $|X|\mid22$ for $(10,3)$ after removing 3 with the radicand. In the second case $T^2=-88/3\equiv1\bmod13$. Thus $D$ reduces to a nonzero square since $\psi_s(\pm1)=\pm1$ and 3 is a square. This excludes 2 and 11. At the ramified prime above three the norm of the unit $z$ reduces to a nonzero square. Hence $y\equiv1\bmod3$.

For **odd** $n$ and $Q=-3$, the direct argument in [the sparse product proof](sparse-products.md#one-pair-remains-for-a-single-factor-of-three) does not require $3\mid n$. For each prime $\lambda\mid y$, Frobenius fixes $a^n=b^n$ modulo $\lambda$. Thus $(-3)^n$ is square in the prime field, giving $(\lambda/3)=1$ by reciprocity.

**Why stop at these parities?** Reversing them replaces the imaginary quadratic field by a real field. The absolute norm of $z$ then need not equal its signed norm. Even if the rational factor in $D=Xz^2$ is positive, absorbing a radicand $d>0$ changes the norm sign since $N(\sqrt d)=-d$. For instance $D=2$ has positive norm 4 in $\mathbb Q(\sqrt2)$ while both its square roots have norm $-2$. This prevents using the local square alone to identify the sign of the positive integer $y$.

## 6. Scope and verification

All the sign arguments work without a height assumption when the square and primitive-divisor conditions of §1 hold. For each of these three pairs in its stated sign ranges, one may thus use any fixed $t/\varphi(m)\ge c>1/(4W)$, since that is all the final comparison needs. The uniform half threshold in the main claim uses the earlier exclusion of every other pair.

[QuadraticLift.lean](QuadraticLift.lean) proves the quadratic descent with a prescribed nonzero $y$, including the exceptional input $D=-y$, and its use with finite products in a larger field. Run **lean -DwarningAsError=true QuadraticLift.lean** with the project imports. See the [axioms](quadratic-lift.txt). The norm identities, local conditions and approximation estimates remain paper arguments. Independent external review is needed.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, audits and exposition.

**Computations.** Run **python3 test_even.py** for the trace identities, fourth-root parity warning and local residue tests. Its extra real-field and eighth-root checks verify norm identities only. Run **python3 audit_quadratic_orbits.py** for the odd-prime construction in §§1–3.
