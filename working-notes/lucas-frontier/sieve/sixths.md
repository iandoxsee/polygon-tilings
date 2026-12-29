# Closing the one-sixth case

Draft for independent review. Ian Doxsee used Astra 6.3 extensively. Assume the constant-translate hypothesis of [sectors](sectors.md) for a prime $q\ge7$. We prove that $k>s$ is impossible for the reference $t=\lfloor q/6\rfloor$. The earlier lower-third argument then forces $k=t$. The bound on $q$ matters here. At $q=5$ the reference is zero and $k=h$ gives the full set, whose sums are constant.

The idea is to read the two lists left after doubling at their first nonzero dyadic test. Those tests must occur at precisely the same scale. At that scale the periodic part of the $F_9$ test cancels, and each list contributes just one count of a residue class. Four scales suffice, with a small exceptional calculation using $F_5$.

## Aligning the two scales

For $k>s$, put $L=h-k$. As in [sectors](sectors.md) the positions left after doubling and complementing are
$$
 E=\{2,4,\ldots,2t\},\qquad O=\{1,3,\ldots,2L-1\}.
$$
All positions $x$ are below $q/3$. The sum on $E\cup O$ is constant for each $F_m$, and is zero for $F_3$ and hence for $F_9$. Write $d=2^i\ge2$, $r=(1+cq)/d$ and $f_{m,d}(y)=\lfloor my/d\rfloor-\lfloor y/d\rfloor\bmod2$. Thus $F_3(r,x)=f_{3,d}(cx)$. At $d=2,4$ we have already seen that $L$ is even and $t\equiv0,3\pmod4$.

Let $B=t+(t\bmod2)>0$ and $a=\nu_2(B)\ge2$. The first nonzero sum over $E$ occurs at $d=2^{a+1}$. For $2\le d\le2^{a+1}$ use $f_{3,d/2}(cj)$ on $1\le j\le B$, since the possibly added endpoint contributes zero. At $d=2$ this vanishes identically. Otherwise each period of $d/2$ has odd weight by the usual floor sum, and the number of periods is odd first at $2^{a+1}$. This also excludes $L=0$. For $v=\nu_2(L)\ge1$ the first nonzero sum over $O$ occurs at $d=2^{v+2}$ by the odd-block calculation in [thirds](thirds.md). Thus $a=v+1$ and
$$
 B=2^{v+1}W,\quad q=12\cdot2^v W+\epsilon,\quad
 L=2^v l,\qquad W,l\text{ odd},\quad\epsilon\in\{-5,-1,1,5\}.
$$

## The two corrections

For $2\le d\le2^{v+2}$ the baseline $f_{9,d}(cx)$ sums to zero separately on each list. On $E$ use the preceding complete periods, with $f_9=f_3+f_3(3\cdot)$ and multiplication by three permuting the residues. On $O$ this same cancellation works on the odd classes up to sign in each complete block of $d/4$ terms for $d\ge4$, and at $d=2$ the baseline is identically zero.

Define
$$
 D_m(M,A,d)=\#\{i:0<di\le M,\quad m\mid A+di\},
$$
zero for $M\le0$. Now $9x/q<3$. On $O$ the odd numerator $9cx$ crosses a multiple of $d$ precisely when $9x>q$ and $9x\equiv q\pmod d$. On $E$ the corresponding conditions are $9x>2q$ and $9x\equiv2q\pmod d$, since the numerator is even. There is at most one crossing, also when $d=2$. Every even $x<q/3$ occurs in $E$, and the congruences already prescribe the parity of $x$. Hence
$$
 D_9(q,2q,d)+D_9(18L-q,q,d)\equiv0\pmod2.
$$
Indeed set $9x=2q+di$ or $9x=q+di$ respectively. Equality at the upper endpoints would require $9\mid3q$ or an odd $x=2L$, both impossible.

Use $d=2^{v+2-j}$ for $0\le j\le\min(3,v+1)$. Here is an exact finite reduction.

* Split according to $18L>q$ or $18L<q$. In the second case the second count is absent. Within each case only $W\bmod6$ and $l\bmod4$ matter. Shifting $W$ by six changes $q$ by a multiple of nine and each active upper bound after division by $d$ by $\pm18\cdot2^j$. Shifting $l$ by four changes the second upper bound by $18\cdot2^j$. These add or remove an even number of periods.
* For $v\ge5$ only $v\bmod6$ matters. Indeed $q,d$ modulo nine repeat, and the bounds before rounding down are
$$
 3\cdot 2^j W+\epsilon/d,\qquad
 2^{j-1}(9l-6W)-\epsilon/d .
$$
Both have integer or half-integer main terms with a nonzero correction of fixed sign and magnitude below $1/2$.
* Thus use $v=1,\ldots,10$, $W=55,57,59$, and $l=11,13$ on the lower side or $55,57$ on the upper side. These representatives realize the required signs. To evaluate $D_m$ for positive $M$, take $u\in[1,m]$ congruent to $-A/d\pmod m$ and use $1+\lfloor(\lfloor M/d\rfloor-u)/m\rfloor$.

The only survivors have $v=1$, $18L>q$, and
$$
 (q\bmod144,L\bmod8)=(19,2),(23,6),(121,2),(125,6).
$$
The short enumeration is reproduced in audit_sixths.py.

## The last four pairs

For $d=2,4,8$ replace nine by five. The even list still has baseline sum zero, since each full period of $f_{5,d/2}$ has even weight. The odd baseline has sum $0,0,1$ respectively, by $L\equiv2\pmod4$ and direct evaluation on odd classes up to sign. As $5x/q<2$, only the odd list can have a correction. Thus the four sums at $d=1,2,4,8$ are
$$
 t-\lfloor q/10\rfloor+C_2,\qquad C_2,\qquad C_4,\qquad1+C_8,
 \qquad C_d=D_5(10L-q,q,d)
$$
modulo two. The first sum counts the even and odd positions above $q/5$. If $10L<q$ the last three already disagree. Otherwise the sums depend only on $q\bmod720$ and $L\bmod8$, by the same period count. Here are their bits in order.

| $(q\bmod144,L\bmod8)$ / $q\bmod5$ | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| (19,2) | 1110 | 0100 | 1011 | 0001 |
| (23,6) | 1101 | 0111 | 1000 | 0010 |
| (121,2) | 0010 | 1000 | 0111 | 1101 |
| (125,6) | 0001 | 1011 | 0100 | 1110 |

None is constant. This completes the contradiction. The separate direct floor checks in audit_sixths.py test 46,174 gaps over the primes $7\le q<2000$. The proof uses the finite reduction above, independently of those sample checks.
