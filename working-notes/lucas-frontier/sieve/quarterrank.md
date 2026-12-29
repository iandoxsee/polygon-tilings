# Exact nullity at the third and quarter cutoffs

The [folded equations](pair_fold.md) have a particularly simple form at two cutoffs. If we first regard the parity function $G$ below as unknown, we get a square operator depending only on the modulus. We compute **all** its rank defects using multiplicative orders. At the quarter cutoff the answer comes from counting cube roots in a finite field.

This is an auxiliary operator. The original position weights must still realize $G$, and the unfolded equations must still hold. A failed test here suffices to rule out a family. A pass does not prove feasibility.

## From floor rows to an operator

Fix an odd $m\ge3$, let $q=3$ or 4, and put $b=\lfloor m/q\rfloor$. The reflected cutoff $m-1-b$ is equivalent by negating positions. Use $f(x)=(x\bmod m)\bmod2$ and $|x|_m=\min(x\bmod m,-x\bmod m)$. For binary weights on units modulo $m$ put

$$
 M=\sum_j X_j,\qquad G(v)=\sum_j X_j f(vj),\qquad g(v)=G(v)+Mf(v).
$$

Then $g$ belongs to the space $V$ of even binary functions on $\mathbb Z/m$ vanishing at zero. It has dimension $(m-1)/2$. Consider

$$
 (L_qg)(v)=g(v+1)+g(v-1)+
 \begin{cases}
 g(v)+g(3v),&q=3,\\
 g(2v)+g(4v),&q=4.
 \end{cases}
$$

Write $B_u(j)$ for the four-floor bit at level $m$ and cutoff $b$. For $1\le v\le (m-1)/2$ we have

$$
 \sum_j X_j(B_{1+v}(j)+B_{1-v}(j))=
 (L_qg)(v)+M\big([v>b]+[v>1]\big)+R(v). \tag{1}
$$

Here $R=0$ except for $q=3$ and $3\mid m$, when $R(v)=[v=m/3]\sum_{j\equiv2\bmod3}X_j$.

Indeed the reflected coefficient is $[|vj|_m>b]+f((1+v)j)+f((1-v)j)$. At the quarter cutoff the indicator is $f(2vj)+f(4vj)$. At the third it is $f(vj)+f(3vj)$ except at $vj\equiv m/3$ when $3\mid m$. Inserting the definition of $g$ subtracts the column at $j=1$ with weight $M$, giving the two bracketed bits. The remaining correction is the discrepancy at $v=m/3$ between the weighted exceptional indicators and the reference column. In particular, treating the endpoints alike in the third-cutoff parity formula would be incorrect.

At a prime lower level use (1) for $v\ge2$ with the unmodified target sum on the left. At the product of two primes first [restore the nonunit rows](pair_fold.md#restore-every-nonzero-row). For a nonzero nonunit $u$ with $l=\gcd(u,m)$, $r=m/l$, add the following offset to the restored target before using (1):

$$
 G(1)+G(l)+M(f(b)+f_r(b)).
$$

This follows from $f(lj)=f_r(j)$. At any level the row at $v=1$ would require the missing multiplier 0. Leave this single value free. After fixing that value, $M$, any correction bit and any offsets, the equation for $g$ therefore has either zero solutions or exactly $2^{\dim\ker L_q}$ solutions, before checking their definitions against the weights.

## The rank formula

For the third cutoff write $m=3^a n$ with $3\nmid n$. The nullity of $L_3$ is the number of orbits of multiplication by 3 on **all nonzero** residues modulo $n$ up to sign, plus $[a>0]$.

For the quarter cutoff take each divisor $d>1$ of $m$. Let $e$ be the least positive exponent such that $2^e\equiv\delta\bmod d$ with $\delta=\pm1$. Set $N=2^e-\delta$. Then

$$
 \dim\ker L_4=\sum_{\substack{d\mid m\\d>1}}\frac{\varphi(d)}{2e}
 \begin{cases}
  1,&3\nmid N,\\
  2,&3d\mid N,\\
  0,&3\mid N,\quad 3d\nmid N.
 \end{cases}
$$

The three alternatives are disjoint since $d\mid N$. For example at $m=3s$ with $s>3$ prime, the contribution from roots of exact order $3s$ vanishes precisely when $3\nmid e$, since then $9\nmid N$ by the powers of 2 modulo 9.

## Proof

Pair functions by summing products over one representative of each nonzero sign pair. Identify $V$ with the polynomials $F=\sum_v g(v)x^v$ in $\mathbb F_2[x]/(x^m-1)$ with equal coefficients at $v,-v$ and zero constant coefficient. Put $D_t=x^t+x^{-t}$, and let $U_k F=F(x^k)$. In the basis $D_t$ indexed by nonzero sign pairs, multiplication by $D_1$ is symmetric and $U_k$ is adjoint to $g(v)\mapsto g(kv)$. Indeed $D_1D_t=D_{t+1}+D_{t-1}$ and $U_kD_t=D_{kt}$, with $D_0=0$. Thus

$$
 L_3^*=1+D_1+U_3,\qquad L_4^*=D_1+U_2+U_4.
$$

The adjoints have the same nullities as the original square maps.

For odd $m$, evaluation on the $m$-th roots of unity in an algebraic closure of $\mathbb F_2$ is injective because the roots are distinct. The values of $F$ satisfy $F(1)=0$, $F(\zeta^{-1})=F(\zeta)$ and $F(\zeta^2)=F(\zeta)^2$. These describe all possibilities. On each orbit of nontrivial roots under inversion and squaring the initial value ranges in $\mathbb F_{2^e}$, where $e$ is as in the formula for its order $d$. These choices have total binary dimension $(m-1)/2$ by counting sign pairs. This proves surjectivity.

For $L_3^*$, restriction to roots of order prime to 3 gives exactly the problem on $n$-th roots. On this part $D_{1/2}$ and $D_{3/2}$ are invertible on $V$ for modulus $n$, since they do not vanish at any nontrivial root. Fractions denote residues modulo $n$. We have

$$
 L_3^* D_{1/2}=D_{3/2}(1+U_3).
$$

The kernel dimension here counts the orbits stated above. For $n=1$ this part is empty. At roots of order 3 the equation imposes no condition because $1+D_1=0$ there and $F(1)=0$. These two roots give one extra binary choice. At every other root of order divisible by 3, the equation determines $F(\zeta)=F(\zeta^3)/(1+\zeta+\zeta^{-1})$ from values already known. The prescription respects inversion and squaring. This completes the third case.

For $L_4^*$, each orbit gives the equation

$$
 Y^4+Y^2+(\zeta+\zeta^{-1})Y=0,\qquad Y\in\mathbb F_{2^e}.
$$

For nonzero $Y$, write $Y=t+t^{-1}$ by solving a quadratic in the algebraic closure. Then $Y^3+Y=t^3+t^{-3}$. Exactly one of the two choices $t,t^{-1}$ satisfies $t^3=\zeta$ since $\zeta\ne\zeta^{-1}$. The condition $Y^{2^e}=Y$ forces $t^{2^e}$ to be $t$ or $t^{-1}$, and cubing forces the choice $t^\delta$. Conversely each $t$ with $t^3=\zeta$ and $t^N=1$ gives a distinct nonzero solution. The group of $N$-th roots is cyclic of order $N$ since $N$ is odd. Thus there is one cube root if $3\nmid N$, three if $3d\mid N$, and none otherwise. Including $Y=0$ gives binary nullities $1,2,0$ respectively. There are $\varphi(d)/(2e)$ orbits of each order, proving the formula.

## Why the larger prime's component is forced

There is a further constraint when $m=ps$ is a product of distinct odd primes $p<s$. Here take $q=4$ or require $3\nmid m$ for $q=3$. Suppose the entire right side of $L_qg=Z$ is fixed, including the missing coordinate and any offsets above. For $r=p,s$ and $l=m/r$, if $l\not\equiv\pm1\bmod r$, then **the values of the coefficient polynomial at the primitive $m$-th roots determine the values at the nontrivial $r$-th roots** for all solutions $g$ realized by position weights. The condition holds automatically for $r=s$.

Indeed every $g$ realized by position weights satisfies
$$
 (\pi_rg)(v):=\sum_{i\equiv v\bmod r}g(i)=g(lv)
$$
where the sum is over residues modulo $m$. Multiplication by each position $j$ permutes the lifts, and the parity sum over the lifts of $v$ equals $f_r(v)+(l-1)/2$. The two constants cancel in the difference defining $g$.

Let $w$ be the difference of two solutions with the same primitive-root values. Put $h_r=\pi_r w$ for both primes. Each $h_r$ is even and vanishes at zero by pairing opposite residues. Then
$$
 w(v)=h_p(v\bmod p)+h_s(v\bmod s).
$$
For the proof, the right side has zero values at the primitive roots in polynomial coordinates, since each summand is periodic with smaller period. At an $r$-th root the coefficient polynomial evaluates via projection $\pi_r$, which reduces exponents modulo $r$. The projection of the right side is $h_r$, since $l$ is odd and the sum of the other function is zero. This verifies the identity at every root and hence on coefficients.

By the first display $h_r(v)=w(lv)=h_r(lv)$. Moreover $L_q h_r=0$ because projection commutes with the shifts and the dilations in $L_q$ under our hypotheses. Applying the scaling $v\mapsto lv$ to this equation preserves every term except the shifts by 1. Thus $(D_1+D_l)h_r=0$ in polynomial coordinates. At a nontrivial $r$-th root $\xi$ the multiplier can vanish only when $\xi^l$ is $\xi$ or its inverse, excluded by hypothesis. The coefficient polynomial also vanishes at 1, so $h_r=0$.

For example at $m=3s$ with $q=4$ and $3\nmid e$ for the order-$m$ orbit, the primitive component is already forced by the nullity calculation. This uses that $L_4$ preserves the decomposition by exact root order, since its dilations act by inverse Frobenius and its shifts by multiplication. All the order-$s$ values are forced too. At most one binary degree of freedom remains, at order 3, for the specified $Z$. This is a statement about $g$, without asserting uniqueness of $X$.

## Application to the two linear tests

For a prime lower level $r$, the ordinary target in a direction fixing its inverse residue is $T(u)=f_r(c/u)+f_r(c)$ for a fixed nonzero $c$ after rescaling. Every odd mixture in that direction retains this same target. Allowing arbitrary $g$ and $M$ in (1), even without enforcing their representation by $X$, eliminates every $c$ at the following primes through 500.

| Cutoff modulo $r$, including reflection | Primes with complete rejection in this relaxed test |
|---|---|
| $\lfloor r/3\rfloor$ | 41, 193, 307, 433 |
| $\lfloor r/4\rfloor$ | 19, 31, 43, 127, 251, 257, 283, 331, 337, 397 |

For any such residue of the cutoff, the direction fixing that prime is therefore impossible regardless of the other distinct odd prime. The same single-prime obstruction excludes the exceptional signs, which use ordinary lower targets. This applies to all partners but only the listed cutoffs. The rank formulas themselves have no prime or cutoff-size bound within their two stated cases.

[The check](quarterrank.py) computes ranks directly over the binary field through modulus 1,199, tests (1) on every unit column through 105, and verifies the listed exclusions independently with the original four-floor rows and both reflected cutoffs. Run with Python 3.10+ and assertions enabled.

~~~sh
python3 -B quarterrank.py
~~~

[Scope and verification](dual.md). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and exposition. Draft for independent review.
