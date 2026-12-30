# Two slopes at a multiple of 24

**Proof draft.** As in [compression](compression.md), take coprime nonzero $P,Q$ with $Q\equiv2\pmod4$, $P^2<4Q$. Let $N=24M$ with $M>1$ squarefree and prime to 6. If the largest prime $q$ of $M$ is neither $1$ nor $-1$ modulo $N/q$, there is a witness at $N$. In fact, we can substitute for this last condition the assumption that $q$ occurs to even order in the cyclotomic factor. The argument leaves odd old-prime valuation open.

The key observation is that two slopes at $N$ agree with a test at 24 before the cutoff reaches $4M$. After that point one slope alone agrees with a different test up to an even number of discrepancies.
![The two cutoff regions](twenty-four.svg)

Suppose there is no witness. Use the prefix $1\le x\le K<N/2$ with $(x,N)=1$ and the sign equations of [compression](compression.md). All sign sums below are modulo two. Put $z=x/M\bmod24$ in $Z=\{1,5,7,11,13,17,19,23\}$ and $i=\lfloor x/M\rfloor$.

**Two tests at 24.** At level 24 take the unit $E_r(\zeta_{24}^u)$ with $uM\equiv1\pmod{48}$ and $r=5,7$. The projected reference trace is $\mu(M)\xi_{24}^*$ where $\xi_{24}^*=\zeta_{24}^u+\zeta_{24}^{-u}$, since the sum of the roots in the $M$ component is $\mu(M)$. Thus the twist on the unit cancels the reference twist. The sign bit $S_r(z)=\lfloor rz/24\rfloor$ consequently satisfies
$$
 \sum_x S_r(z)=\sum_{m\in\{4,8,12,24\}}[2(r^{-1}\bmod m)>m]=1
$$
for both $r$. This uses the same [norm projection](compression.md#why-the-paired-equation-holds) and inverse calculation as the top equation, with $24$ in place of $N$.

**Two tests at $N$.** For $b=4,6$ choose an even positive $a$ with $aM\equiv b\pmod{48}$. Then $1+aM$ is prime to $N$. Its sign bit is
$$
 G_b(z,i)=\lfloor(bz+i)/24\rfloor
$$
since $ax-bz$ is divisible by 48. For $D\mid M$, $m\in\{4,8,12,24\}$ the inverse of $1+aM$ modulo $mD$ is $1+cD$ with $0\le c<m$ and
$$
 c\equiv-b(D(1+b))^{-1}\pmod m.
$$
Indeed $D\mid M$, and the displayed choice solves the congruence modulo $m$. The value cannot equal $mD$, and the upper-half bit is $[2c\ge m]$. For each $b$ and every $D\bmod24\in Z$ the sum of these four bits is one. Thus $\sum_x G_b(z,i)=0$ since $M$ has an even number of divisors.

**Comparison.** The following rows are in the order of $Z$. Each entry is a bit.

| Test | 1 | 5 | 7 | 11 | 13 | 17 | 19 | 23 |
|---|---|---|---|---|---|---|---|---|
| $S_7=G_4+G_6$ for $0\le i<4$ |0|1|0|1|1|0|1|0|
| $S_5=G_4$ for $4\le i<12$ |0|1|1|0|0|1|1|0|

If $K<4M$ the first row gives $1=0$. Otherwise the second row applies after $4M$. On the earlier part $G_4$ differs from $S_5$ precisely at $z\equiv-1\pmod6$. The number of such positions is even. Indeed inclusion-exclusion substitutes $x=(M/D)j$ and counts $1\le j<4D$ with $j\equiv-D\pmod6$, summed over $D\mid M$. Writing $D=6h\pm1$ gives exactly $4h$ choices in either case. Thus $\sum_x G_4=\sum_x S_5$, again impossible.

The table and inverse bits are verified by `python3 audit_twenty_four.py`. Draft developed with substantial assistance from Astra 6.3.

[Level24.lean](Level24.lean) verifies the modular inverse table, both pointwise comparisons and the inequalities giving the discrepancy count for all $D=6h\pm1$. The transfer from Lucas valuations to the test equations and the summation argument remain on paper. Run `bash verify_aligned_slopes.sh` for all three Lean files. Ian Doxsee used Astra 6.3 extensively.
