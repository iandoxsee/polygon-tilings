# Two floor-sum witnesses at every prime above five

This note simplifies the prime part of the [reciprocity argument](../reciprocity/signs.md). The two prime tests are purely combinatorial. See [the checker](primecheck.py) and [its output](primecheck.txt). It assumes neither Lucas identities nor elliptic curve estimates. Its application to Lucas sequences requires the necessary condition (1) there.

Let $p>5$ be prime. For any odd integer $v$ prime to $p$ set
$$
 J_p(v)=\sum_{p/6<j<p/2}\left\lfloor\frac{jv}{p}\right\rfloor\pmod 2.
$$
Write $\chi_p$ for the Legendre character in additive notation, zero on squares and one on nonsquares.

**Claim.** The function $J_p$ is neither identically zero nor equal to $\chi_p$.

## The zero pattern

Let $r=\pm1$ satisfy $p\equiv r\pmod3$. Write $p=3Dh+r$ with $h$ odd and $D$ a power of two, $D\ge2$. If $D=2$ use $v=3$. Its sum is $\lfloor p/2\rfloor-\lfloor p/3\rfloor=h$, odd.

If $D\ge4$ use $v=p+D$. The interval contains $Dh$ consecutive integers, so their sum is even. It remains to sum $\lfloor Dj/p\rfloor$ on this interval. For $X=2,6$ count by heights:
$$
 S_X=\sum_{j=1}^{\lfloor p/X\rfloor}\left\lfloor\frac{Dj}{p}\right\rfloor
    =\sum_{1\le i<D/X}\left(\lfloor p/X\rfloor-\lfloor ip/D\rfloor\right).
$$
Indeed $i$ contributes for $ip/D<j\le\lfloor p/X\rfloor$, since $i<D$ and $p$ is odd. Here $\lfloor ip/D\rfloor=3hi-[r=-1]$, and $\lfloor p/X\rfloor$ has parity $[r=-1]$. Thus $S_X$ has the parity of the sum of the integers $1\le i<D/X$.

For $D=4$, $S_2$ is odd and $S_6$ is zero. For $D\ge8$, $D/2-1\equiv3\pmod4$ and $\lfloor D/6\rfloor\equiv1,2\pmod4$, since powers of two from 8 onward are 8 or 16 modulo 24. Hence $S_2$ is even and $S_6$ odd. In either case $J_p(p+D)=1$.

## The character pattern

For odd $v$ the full floor sum from $j=1$ through $(p-1)/2$ equals $\chi_p(v)$ modulo two by Eisenstein's form of Gauss's lemma. Indeed the absolute centered remainders of $vj$ permute those integers, and the number of negative centered remainders counts the sign. Passing to least nonnegative remainders changes the sum parity once per negative remainder, since $p$ is odd. Therefore it suffices to find $v$ making the **short** floor sum through $t=\lfloor p/6\rfloor$ odd.

If $p\equiv3\pmod4$, take $v=-1$. The short length $t$ is odd. If $p\equiv1\pmod4$ and $t\equiv2\pmod4$, take $v=p+2$. Each short summand equals $j$, so the sum is odd.

Only $p\equiv1,5\pmod{24}$ remain. Write $p=3Dh+r$ with $r=1$ or $5$, $D\ge8$ a power of two, $h$ odd. This is possible because $p>5$. Again take $v=p+D$. Since $t=Dh/2$ is divisible by four, the short sum has parity $S_6$. For $i<D/6$ one still has $\lfloor ip/D\rfloor=3hi$ since $ri<D$. The preceding height count gives odd parity as desired.

## Reducing prime powers without norms

The elementary identities here concern the **full** necessary condition with arbitrary $h$, not a test restricted to $h=1$. For odd $m>3$ let $J_m$ have the same definition with the additional restriction $(j,m)=1$, and write $E_m(h,u)=J_m(hu)-J_m(h)$ modulo two, for $m\nmid h$, $u$ odd and prime to $m$.

**Repeated primes above three.** If $m=sM$ with the same prime factors as $M$ and $(s,6)=1$, then
$$
 E_m(sg,u)=E_M(g,u).
$$
In fact the summand $D(j)=\lfloor jgu/M\rfloor-\lfloor jg/M\rfloor$ is periodic modulo $M$ and invariant under reflection modulo two on units. Every complete period sums to zero by pairing. For $s=6c+1$ the interval is $(cM+M/6,3cM+M/2)$, equivalent to $(M/6,M/2)$. For $s=6c-1$ the interval is $(cM-M/6,3cM-M/2)$. The first piece up to $cM$ reflects to $(0,M/6)$ and the final piece contributes $(0,M/2)$. Their difference modulo two is the desired interval. The indicator $[m/q^{v_q(m)}\mid sg]$ descends to $[M/q^{v_q(M)}\mid g]$.

**The vanishing step in the reciprocity proof.** Let $q>3$ be prime, $s=q^v$, $v>0$, $d>1$ odd, $q\nmid d$, $d\nmid g$. Allow $E_3$ by the same definition. Then
$$
 E_{sd}(sg,u)=E_d(g,u)-E_d(qg,u).
$$
Indeed first test only $(j,d)=1$ and use the same interval reduction, with $M=d$. Remove multiples $j=qk$ by that argument again, with $s/q$ and $qg$. If $q\equiv\pm1\bmod d$, this difference is zero by periodicity and reflection, since $u$ is odd. This replaces the norm computation for $d\nmid h$ in §3 of the reciprocity draft, after replacing $h$ by $q^v h$ by Frobenius.

**One factor of three.** For odd $M>3$ prime to 3,
$$
 E_{3M}(3g,u)=E_M(3g,u).
$$
Indeed on $(M/2,3M/2)$ first require only coprimality to $M$. This complete period cancels by reflection. The removed multiples of three, written $j=3i$, contribute precisely $E_M(3g,u)$. Odd unit lifts avoiding three exist by the Chinese remainder theorem. Multiplication by three permutes residue classes modulo $2M$, so the full necessary condition descends to $M$.

Consequently for $m=p^e$ or $3p^e$ with $p>5$, the necessary condition would force one of the two impossible patterns at $p$. If $p=5$ and $e\ge2$, retain level 25 where $J_{25}(3)=1$ and $J_{25}(7)=0$ but $\chi_5(7)=1$. This leaves only $m=5,15$ in these families. For ordinary Fibonacci, $m=15$ is ruled out directly since the only possible extra prime 5 has coincident roots and cannot divide the cyclotomic factor when the index is not a power of 5. At $m=5$, $a=0$ gives $F_5=5$, and $a>0$ rules out the extra prime in the same way.

The simplification removes the Hasse-bound argument for the single-prime case and the special higher-power Jacobi comparisons there. The general reciprocity implication, composite squarefree levels and mixed multiples of nine remain separate steps.
