# A moving multiplier for two arbitrary odd primes

**Proof draft for review.** Take odd primes $p<q$, $N=pq$. Write $J_N$ for the integers $1\le j<N/2$ prime to $N$. For any odd $r$ prime to $d$ use the sine sign
$$
 S_d(r,j)=\lfloor rj/d\rfloor+\lfloor j/d\rfloor\bmod2 .
$$
These are the signs of the real cyclotomic units $\zeta_d^{(1-r)/2}(1-\zeta_d^r)/(1-\zeta_d)$, with one denoting a negative sign.

**Claim for $p\ge5$.** For an integer $0<T<q$ let $I=J_N\cap[1,T]$ and $L_d(r)=\sum_{j\in I}S_d(r,j)$. The following simultaneous requirements are impossible.

1. $L_N(r)=L_p(r)$ for every odd $r$ prime to $N$.
2. Either $L_p$ vanishes identically, or $q\equiv\pm1\bmod p$.
3. Require the local equations of §1 below, including the tests of $-1$ and of a trace at level $q$.

Thus there is **no size, relative growth, signature rank or class number hypothesis**. The cutoff must lie in the first strip $0<T<q$. For $p=3$ use [the full proof](edge3.md) with its individual trace tests. The new argument is for $p\ge5$.

**Lucas consequence.** Use coprime nonzero integers $P,Q$ with distinct characteristic roots of nontorsion ratio. Put $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$. At $n=N,2N$ respectively put $s=1,-1$ and $z=s(P^2/Q-2)$. Suppose $n>30$ and $P$ even or $4\mid Q$. There is a prime outside $P^2-4Q$ dividing $U_n$ for the first time with odd valuation whenever
$$
               2\cos(2\pi/p)<z<2\cos(2\pi/N).
$$
For example, at $n=pq$ with nonreal roots and $\theta=\arccos(|P|/(2\sqrt Q))$, the interval is $1/(pq)<\theta/\pi<1/p$. For a fixed sequence each $p$ in this range works with every sufficiently large $q$. The result says nothing by itself about real roots.


![The Legendre bit changes too often for two extra endpoints to imitate it.](firststrip.svg)

## 1. Why the local equations hold

For clarity, the full system uses a bit $E$. For $E=0$ require $L_p=0$. For $E=1$ require $q\equiv\delta=\pm1\bmod p$. In both cases put $\chi_q$ equal to the Legendre bit modulo $q$ and require
$$
 |I|=E\chi_q(-1),\qquad
 \sum_{j\in I}|pj|_N=E\chi_q(2)\pmod2
$$
where $|x|_N$ denotes least absolute residue magnitude. Here the second equation is required also with $p$ replaced on the left by $p a$ for every $a$ prime to $q$, with unchanged right side. Only $p=5$ below needs these extra tests.

Suppose the Lucas conclusion fails. Use $K=\mathbb Q(\zeta_N)^+$, $\eta_i=\zeta_N^i+\zeta_N^{-i}$, $D=sQ(z-\eta_1)$. The [norm and reciprocity argument](edge3.md#4-why-a-missing-prime-would-give-1) applies with $p$ replacing three. A prime of the norm above $p$ is impossible because a reduced root ratio of order divisible by $q$ would require $q\mid p\pm1$. At $q$ itself a divisor requires $p\mid q\pm1$. There is at most one ideal dividing $D$ above $q$, of residue degree one. Write $E$ for its valuation parity or zero if absent. The signs up to complement form the prefix in the claim, since $\eta_j$ decreases and the threshold lies strictly between positions one and $q$.

Adjust $D$ by a sign to make it square modulo four, as in the same argument. Hilbert reciprocity against any unit gives the sign pairing at infinity equal to $E$ times its local character at $q$. The units used here have positive norm. For $-1$ and all units from the real $p$ and $q$ fields this follows from the even degrees. For $S_N$ subtract from the full sum of floors the multiples of $p$ and $q$. By Eisenstein's lemma the resulting parity is the bit of $(r/N)(r/p)(r/q)=1$ in Jacobi notation. At the place above $q$ the $N$th root reduces to order $p$, and raising it to $q$ either fixes or inverts it. Thus the units giving $S_N$ and $S_p$ reduce identically. The trace $\eta_{p/2}$ with sign bit $|pj|_N\bmod2$ reduces to two. This proves the system.

## 2. The smaller prime fixes the incomplete block

Write $[x]_p$ for the least nonnegative residue and put
$$
 f(c)=\sum_{j\in I}[cj]_p\bmod2,\qquad H=f(1)\bmod2 .
$$
Then $L_p(r)=H+f(r)$ for odd $r$, by subtracting the two floors in the definition of the sign and using their residues modulo $p$. Choose $r=1+cq$ with $c$ even. The inequality $j<q$ gives
$$
             L_N(r)=\sum_{j\in I}\lfloor cj/p\rfloor=f(c)\pmod2 .
$$
Every $c$ modulo $p$ is available except $-1/q$. When $E=0$, $f(c)=0$ at all these arguments. Since $f(c)+f(-c)=|I|\bmod2$ for nonzero $c$, a pair of available opposites forces even size and restores the missing zero. Thus $H=0$.

When $E=1$, $f(c)=H+f(1+\delta c)$ for $c\ne-\delta$. For $\delta=1$ this gives $f(c)=H[c]_p$ by walking up from zero. For $\delta=-1$ put $c=0$ to get $f(1)=H$, and for $c\ne1$ use $f(1-c)=|I|+f(c-1)$. At $c=1$ this latter identity is unavailable. Instead start at zero and walk backwards through $-1,-2,\ldots,1$ using $f(c-1)=H+|I|+f(c)$ for $c\ne1$. This gives $f(1)=0$ and hence $H=0$.

In both cases, writing $w=|I|\bmod2$, we obtain
$$
        L_N(r)=L_p(r)=w\big(1+[r]_p\big)
                        =w\lfloor r/p\rfloor\bmod2 . \tag{1}
$$
Indeed for $\delta=1$, reflection gives $w=H$, and for $\delta=-1$ the backwards walk gives $f(c)=w[-c]_p$. For $E=0$ both sides are zero.

Fold $T\bmod p$ by taking $u=\min([T]_p,p-1-[T]_p)$. For any multiplier $a$ prime to $p$, add $f(3a)$ and $f(a)$. This is the sum of
$$
       J_a(j)=[p<3[aj]_p<2p]
$$
over $1\le j\le u$, since complete periods cancel and the bit is even under reflection. The formula for $f$ says this sum equals $wJ_a(1)$. If $w=0$, the [dyadic prefix theorem](dyadic.md) forces $u=0$ or $u=(p-1)/2$. The latter is impossible since $L_p$ would then be the nonzero Legendre character by Eisenstein's lemma, counting complete periods of the folded signs twice.

If $w=1$ the [lower third](dyadic.md#lower-third) forces $u=1$ whenever $u\le p/3$. Otherwise replace the prefix by its complementary tail and double its positions modulo sign. The full sum is independent of multiplier, so the sum on the odd positions $p-2j$ of that tail together with the single position two must be constant in $a$. At $a=1/4\bmod p$ the odd positions contribute zero and two contributes one, by the lower-third floor formula. At $a=1$ all contributions are zero. Here $p\ge7$ so two is below $p/3$, as are all those odd positions. At $p=5$, $u=2$ is already impossible because the full sum is constant and $J_a(1)$ varies.


Consequently $I$ is the list through $pb$ with multiples of $p$ omitted, with just one modification if $w=1$. In that case toggle the entry $x=pb+e$ for $e=1$ or $-1$. A toggle adds or deletes an entry. In either case $pb-1\le q$ and the only possible equality would delete $q$. If $b=0$ then $I=\{1\}$ and (1) fails at $r=p+2$, prime to $q$ since $w=1$ requires $q\equiv\pm1\bmod p$.

## 3. Turn a complete block into a Legendre symbol

Take $B=2^{v_2(b)}$, $D=2B$. Choose $0<c_0<D$ with $c_0q\equiv-1\bmod D$. Vary
$$
       c=c_0+Dk,\qquad r=(1+cq)/D,\qquad k=0,\ldots,p-1 .
$$
Omit $p\mid c$ and $p\mid r$, one position each. There is no problem with $q\mid r$ since $Dr\equiv1\bmod q$. To allow both parities of $r$ in (1), add $N$ to an even multiplier. With $H'=\sum_{j\in I}j\bmod2$ this gives
$$
 \sum_{j\in I}\left\lfloor\frac{rj}{N}\right\rfloor+
 w\left\lfloor\frac{r}{p}\right\rfloor+
 (1+r)(H'+w)=0\bmod2. \tag{2}
$$
For $j<q$ replace $rj/N$ in the floor by $cj/(Dp)$ since the discarded numerator is $j/q<1$. The same holds at $j=q$ since $p\nmid r$.

For odd $c$ prime to $p$, the contribution of the complete list is
$$
 \sum_{1\le j<pb,\ p\nmid j}\left\lfloor\frac{cj}{Dp}\right\rfloor
       =\chi_p(c)+\frac{p-1}2\,\frac{c-1}2\bmod2. \tag{3}
$$

Indeed a period of $Dp$ positions has even total by subtracting the two complete floor sums for $Dp,D$. Translating by that period also adds an even total. Since $b/B$ is odd, it suffices to treat $b=B$. For $M=Dp,D$ count lattice points in the rectangle $1\le j<M/2,\ 1\le i<c/2$ on either side of $Mi=cj$. Subtract the two resulting identities. The rectangle areas differ by the even number $B(p-1)(c-1)/2$. This leaves
$$
 \sum_{1\le i<c/2}\left(\lfloor Dp\,i/c\rfloor-\lfloor D i/c\rfloor\right).
$$
Its parity is the bit of the Jacobi symbol $(p/c)$ by Eisenstein's lemma, adding $c$ to both even numerators to make them odd. Reciprocity proves (3).

## 4. Two endpoints cannot follow the Legendre character

Write $h=(p-1)/2$. The complete list has sum of positions $bh\bmod2$ by counting odd entries. Thus $H'+w=b(h+w)\bmod2$. The second term of (3) changes by $hB\equiv hb\bmod2$ on increasing $k$ by one. If $w=0$ this cancels the change in the last term of (2). Then $\chi_p(c)$ would be constant except at the two omitted indices. Since $c$ runs over all residues and each bit has $h\ge2$ nonzero representatives, this is impossible.

Suppose $w=1$. The extra term at $x$ is
$$
 \left\lfloor\frac{cx}{Dp}\right\rfloor
 = c\frac{b/B-1}{2}+\frac{c-1}{2}
    +\left\lfloor\frac12+\frac{e(k+c_0/D)}p\right\rfloor .
$$
Its first two terms change by $b\bmod2$ in total. Thus once again the changes cancel those in (3) and the last term of (2).

On $0\le k<p$ the last floor has parity $[k\ge u]$ for $u=h$ or $h+1$ since $0<c_0/D<1$. The term $\lfloor r/p\rfloor$ has parity $r+[r]_p$. Consequently on the retained indices
$$
       \chi_p(c_0+Dk)+[k\ge u]+k+
       [(1+\delta(c_0+Dk))/D]_p \quad\text{is constant}. \tag{4}
$$

Follow the cyclic order of $k$ modulo $p$. The last three terms combined can change on at most two edges. The indicator has its interior jump and a wrap at zero. The parity of $k$ toggles except at the wrap. The residue moves by $\pm1$ modulo $p$, so its parity toggles except at its own wrap. These rules give at most the interior jump and the residue wrap, even when the wraps coincide.

On the edges with neither endpoint giving $c=0$, the Legendre bit changes exactly $(p-1)/2$ times. Indeed $(c+D)/c$ runs through all nonzero residues other than one. Dropping the vertex giving $r=0\bmod p$ removes at most two such changes. For $p\ge11$ this contradicts (4).

At seven, the [audit](audit_firststrip.py) checks (4) directly. It loops over $c_0\bmod7$, the six nonzero values of $D\bmod7$, $\delta=\pm1$ and $u=3,4$. In each of the 168 cases both bits occur among the five retained indices. This is a finite part of the proof, independent of $q$.


## 5. At five the doubling argument returns

Take $p=5$, $w=1$. We claim
$$
            \sum_{j\in I}|aj|_N=|a|_5\bmod2\qquad(q\nmid a). \tag{5}
$$
For a unit $a$ use (1) on an odd representative $r$ of $a$ and on $2r+N$. The sum of their sign bits at $j$ is the sign bit of $\eta_{a/2}$ by the double-angle identity. The right side is this same bit evaluated at $j=q$. In particular the sum at $a=1/2$ is zero. For each $j<q$ the bits at $1/2$ and $5/2$ agree since the even arguments halve directly and the odd arguments give $(N-j)/2,(N-5j)/2$. The local test therefore gives $\chi_q(2)=0$. This proves (5) also for multiples of five. Since $w=1$, we have $E=1$, $\chi_q(-1)=1$ and $q\equiv7\bmod8$.

Put $y=T/q$. At even $a$ the left side of (5) counts, modulo two, the thresholds
$$
 s_i=5i/(2a)<y,\qquad i>0\text{ odd},\qquad [\lfloor qs_i\rfloor]_5\text{ even}.
$$
Indeed $|aj|_N\bmod2$ changes when $j/q$ crosses a threshold. There is no tie, and the number of entries through an integer $l$ is $l-\lfloor l/5\rfloor$, of parity $[l]_5$. The whole list has odd size.

The tests $a=2,4,10,20$ force $q\equiv-1\bmod40$ and $y>7/8$. To reproduce the short [table check](audit_firststrip.py), take $q=31,39\bmod40$, the only possibilities from $q\equiv7\bmod8$ and $q\equiv\pm1\bmod5$. Increasing $q$ by 40 preserves the threshold residues. Split $(0,1)$ at the thresholds for these four multipliers and compare parities with (5).


Start at $m=8$ with $m$ a power of two, $q+1=5mv$ and $y>1-1/m$. For odd $i<2m$ the residue of
$$
                \left\lfloor\frac{qi}{2m}\right\rfloor
                  =\left\lfloor\frac{5vi}2-\frac{i}{2m}\right\rfloor
$$
is four for even $v$, and two or one for odd $v$ according as $i<m$ or $i>m$. If $v$ were odd, the test at $a=m$ would therefore count exactly the positive odd $j$ with $5j<m$. All their thresholds are below $1/2$. For $m=4,8,12,16\bmod20$ these counts have parities $0,1,1,0$ respectively, the opposite of $|m|_5\bmod2$. Hence $v$ is even. At $a=5m$ all $m$ thresholds are active, all but the last already below $y$. To obtain zero the last must also be below $y$. This gives $y>1-1/(2m)$ and doubles $m$ indefinitely, impossible.

## Scope

For $2^e p^a q^b$ with $a,b\ge1$ and $e\ge0$, take the base $n=pq$ if $e=0$ and $2pq$ otherwise, still requiring $n>30$. Apply [sampling](index-reduction.md#what-changes-under-sampling) with stride $t=2^e p^a q^b/n$. Test the coefficient and angle conditions on $(\alpha^t+\beta^t,Q^t)$, where $\alpha,\beta$ are the characteristic roots. No bound on the exponents is needed but the angle changes. The complementary angular range for $p>3$ and the general odd-coefficient shifts are unresolved here.

The finite tables in [Lean at five](FirstStripFive.lean) and [at seven](FirstStripSeven.lean) use kernel evaluation. Run each with Lean 4.24.0 and no external imports. Reduction to these tables is a paper argument. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, tests and exposition.


## More than two primes

The same argument works when **one partial interval survives projection**. Let $M$ be odd squarefree with at least two prime divisors. Write $q$ for its largest prime and take any other prime $p\mid M$. Set $D=pq$, $R=M/D$. Take $n=M,2M$ under the same hypotheses as in the claim's Lucas consequence. Let $T$ be any integer cutoff for the sign prefix at $M$, so the selected units have $2\cos(2\pi j/M)>z$. For $a\mid R$ put
$$
 y_a=\lfloor T/a\rfloor\bmod D,\qquad k_a=\min(y_a,D-1-y_a).
$$
Discard $k_a=0,(D-1)/2$. Suppose exactly one entry remains, with $k_a<q$ or $p=3$. Then there is a witness.

Indeed pair the top factor with units from the field of conductor $D$. The same norm argument applies since at any smaller prime dividing $M$ the order would have to be a multiple of $q$. At a returning $q$ the reduction of a primitive root of unity of order $D$ has order $p$. If $E=1$ then $q\equiv\pm1\bmod p$ and the residue degree is one. For each of the test units with positive norm at level $D$, inclusion-exclusion on $R$ gives the sum of the signs at $aj$ through $k_a$ on $J_D$ for every $a\mid R$, added modulo two. Indeed whole periods cancel in opposite pairs and reflection gives the stated cutoff. Both discarded lengths contribute zero. This is the same calculation as in [the divisor projections](levels-lean.md).

For the surviving interval, replace every test unit by its conjugate under $a^{-1}\bmod D$. This cancels the dilation at infinity. The simultaneous local comparison between $D$ and $p$ remains valid, since the two units are conjugated compatibly. The other required local bits are independent of this change. Thus we get precisely the impossible first-strip system, or for $p=3$ the impossible [full-prefix system](edge3.md). This proves the assertion.


In particular if $p$ is the smallest prime divisor of $M$ and $p_2$ the second smallest, every $1\le T<p_2$ works. For example $M=5\cdot7\cdot11$ and $T=6$ give $k_1=6$ and $k_7=0$ at $D=55$. At $T=55$ for the very same $M$ the roles switch. The top interval disappears after folding and the term removing multiples of seven supplies the surviving length seven. More than one partial term may survive in general.

The [opposite-end argument](upperstrip.md) handles a second strip for $p\equiv3,5\bmod8$. The direct regression in [the audit](audit_firststrip.py) tested 193,083 distinct prefixes on 1,275 prime pairs with $5\le p<q\le250$. This finite check is separate from the proof tables.
