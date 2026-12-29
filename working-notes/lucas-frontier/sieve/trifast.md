# Three distinct odd primes, including 3

**Computer-assisted proof draft for review.** Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$. Let $U_0=0$, $U_1=1$ and $U_{j+2}=P U_{j+1}-Q U_j$. A witness at $n$ is a prime outside $P^2-4Q$ dividing $U_n$ to odd order and dividing no earlier positive-index term.

**Proposed theorem.** If $3<p<q$ are primes, there is a witness at each of $3pq$ and $6pq$. Neither prime has an upper bound.

**Idea.** One might remove multiples of 3 and $p$ by inclusion–exclusion, which would give four different endpoints. Instead leave the restriction $3\nmid j$ inside the sums. The problem still has two endpoints. The same cancellation as in the [two-prime argument](transport.md) survives because the extra restriction is periodic. The reduction works for an arbitrary fixed odd squarefree multiplier $m$ in place of 3. We have completed the finite check here only for $m=3$.

![The two surviving residue classes disappear after refining the tests](trifast.svg)

[Lean now verifies both filtered transfers](filtered.md) and a finite exclusion at $q=29$ in two encodings. The [limit of fixed test lists](variable-obstruction.md) explains why varying the number of factors changes the problem.

## 1. Two filtered prefixes

Take $N=mpq$ odd and squarefree with $p<q$ primes, with $q$ its largest prime. Assume no witness at $N$ or at $2N$, fixing one such index. By [the discriminant argument](sqfree.md), $q$ contributes odd valuation to the cyclotomic factor,
$$
 q=cmp+e,\qquad e=-(-1)^{(q-1)/2},\quad c\equiv2\bmod4.
$$
For a unit $d$ modulo $q$, write $d_0$ for any odd lift. Define the binary sum
$$
 T_q(k,d;r)=\sum_{\substack{1\le j\le k\\(j,m)=1}}
 \left(\left\lfloor (dr)_0 j/q\right\rfloor+
 \left\lfloor d_0 j/q\right\rfloor\right) \pmod2.
$$
At $q\mid j$ the summand is zero. At other positions it is unchanged if $j$ or $d$ changes sign, and is periodic in $j\bmod q$. The whole filtered summand is periodic modulo $mq$ and sums to zero over a period by reflection.

The [projection to the largest prime](shifts.md#1-project-to-a-single-prime) uses the conjugate indexed by $(mp)^{-1}\equiv-ec\bmod q$. In the real contribution, first sum over positions coprime to $m$, then subtract those divisible by $p$. On replacing $j$ by $pi$ in the second sum the step becomes $m^{-1}$. As in the [two-prime argument, §1](transport.md), we therefore require
$$
 T_q(A,m^{-1};r)+T_q(B,c;r)=
 [2(r^{-1}\bmod q)>q]+\lambda_q(r), \tag{1}
$$
where $\lambda_q(r)$ is the nonsquare bit modulo $q$. For the top cutoff $k<N/2$, take $A=\lfloor k/p\rfloor$ and fold $k\bmod mq$ by reflection to obtain $B$. Thus both endpoints belong to $[0,mq/2)$ and we may allow them to vary independently. This deduction uses the earlier Hilbert-symbol comparison.

## 2. Transport for any fixed odd squarefree multiplier

Take $L=60$ or $120$, $R=2L$, $q>R$ and the tests $-1$ and $a/b$ with coprime $a,b\mid L$ excluding $1/1$. The right side of (1) depends only on $q\bmod R$ by [the original test argument](transport.md#2-a-finite-set-of-tests). The full left side depends only on
$$
 \begin{gathered}
 e,\quad c,p\bmod R,\quad A,B\bmod mR,\\
 \lfloor LA/q\rfloor,\quad\lfloor LB/q\rfloor,\quad
 \lfloor LcB/q\rfloor\bmod LR.
 \end{gathered} \tag{2}
$$

Since $q=cmp+e$, the data determine $q\bmod mR$ even when $m$ and $R$ have common factors. Here is a proof that includes endpoints equal to multiples of $q$. In each sum evaluate the fraction and subtract the $1/1$ contribution. For the first prefix choose the odd representative $(a+Kq)/(mb)$ with $K=(mb-a)q^{-1}\bmod 2mb$. The base summands are $\lfloor Kj/(mb)\rfloor$ on $(j,m)=1$. Over $mR$ positions the total is even. Pair at distance $mL$, which preserves the filter and adds $KL/b$ to the floor, with $L\varphi(m)$ eligible pairs. Count crossings for each $1\le i\le\lfloor aA/q\rfloor$, on the positions solving $Kj+i\equiv0\bmod mb$ with $j\ge\lceil iq/a\rceil$. The latter bound is known modulo $2mb$ since $q$ is known modulo $mR$ and $ab\mid L$. As the filter is periodic modulo $m$, this determines the parity of each count.

For the second prefix take $(ca+Kq)/b$ with $K=(b-ca)q^{-1}\bmod 2b$. The base sum is periodic for the same reason. For each $1\le i\le I=\lfloor caB/q\rfloor$ and each $0\le y<mb$ with $(y,m)=1$ and $Ky+i\equiv0\bmod b$, count the positions congruent to $y$ from $\lceil iq/(ca)\rceil$ through $B$. Their number is
$$
 \left\lfloor\frac{B-y}{mb}\right\rfloor
 -\left\lfloor\frac{imp-ay+\lfloor(ei-1)/c\rfloor}{amb}\right\rfloor.
$$
The minus one accounts for equality at a crossing.

Freeze $v=\lfloor(ei-1)/c\rfloor$. Over $R$ consecutive heights, for each admissible $y$ the congruence permits $2L/b$ heights. Pair heights at distance $L$. The two upper floors agree and the lower floor changes by $pL/(ab)$. The total number of pairs, summed over the $b\varphi(m)$ admissible classes, is $L\varphi(m)$, even. Thus moving either end of a piece by a multiple of $R$ preserves parity for the frozen expression.

The pieces are cut at multiples of $c$. For $e=1$ each boundary belongs to the previous piece, for $e=-1$ to the next. Exactly $\lfloor aB/q\rfloor$ boundaries have been reached, counting a possible empty trailing piece. This number follows from $\lfloor LB/q\rfloor$. The final height $I$ is known modulo $R$ from $\lfloor LcB/q\rfloor\bmod LR$. This proves (2) for fractions. For $-1$ each summand is one except at multiples of $q$, where it is zero. The total number coprime to $m$ through the endpoint is known modulo two from the endpoint modulo $mR$. The number to subtract is determined by $\lfloor A/q\rfloor$ or $\lfloor B/q\rfloor$ since $q$ is prime to $m$.

## 3. Auxiliary representatives and refinement

Take
$$
 C=LR+(c\bmod R),\qquad D=LR+(p\bmod R),\qquad V=CmD+e.
$$
This auxiliary modulus is odd and prime to $mLC$. To realize the first endpoint, preserve its coarse cell $\lfloor LA/q\rfloor$ and its residue modulo $mR$. For the second put $s=\lfloor LB/q\rfloor$, $u=\lfloor LcB/q\rfloor$. Choose the least $u'\ge sC$ congruent to $u\bmod LR$. Then $u'<(s+1)C$. Choose the second endpoint in $[Vu'/(LC),V(u'+1)/(LC))$ with the original residue modulo $mR$. Both choices are possible since $V/(LC)>mR$. As both coarse cells are preserved, the endpoints remain in the lower half of the new list. Thus testing every prefix on the new list suffices.

In refining $L$ to $2L$, each residue of $c,p$ modulo $R$ has two lifts. Each endpoint residue modulo $mR$ likewise has two lifts. A coarse cell $s$ becomes $2s$ or $2s+1$. A fine index $u\bmod LR$ becomes $2u$ or $2u+1$ modulo $2LR$, with either lift modulo $4LR$. These options include the actual data at the finer scale, even when the auxiliary list at the first scale was much shorter than the original input.


## 4. Exhaustion for $m=3$

For $q\le240$ there are 22 pairs with $3p\mid q-e$. [A direct calculation](audit_trifast.py) uses every nonzero residue modulo $q$ in (1) and all possible independent endpoints. No pair passes.

For $q>240$ start with $L=60$. Take both signs of $e$, all odd residues $p\bmod120$ prime to 3 and all $c\equiv2\bmod4$ modulo 120, keeping $(3cp+e,60)=1$. When $e=1$ we also use [the discriminant argument, §§3–4](sqfree.md). Then $3p\equiv1\bmod4$ and every prime divisor of $c/2$ is $1\bmod4$, requiring $p\equiv3\bmod4$ and $c\equiv2\bmod8$. The [first scan](trifast.cpp) tests all 1,260 resulting classes. Of these, [two have matches](trifast.txt) in the 45 tests,
$$
 (e,c,p)=(-1,82,5),\qquad(-1,38,115)
$$
where $c,p$ are residues modulo 120.

The scan takes $(u,b')=(1,3b)$ on the left and $(C,b)$ on the right. In a block $s=\lfloor Luj/V\rfloor$ the floor for $a/b$ is
$$
 \left\lfloor\frac{Kj+\lfloor sa/L\rfloor}{b'}\right\rfloor,
 \qquad K=(b'-ua)V^{-1}\bmod 2b'.
$$
When $\lfloor sa/L\rfloor$ increases to $z$, exactly those residues with $Kj+z\equiv0\bmod b'$ toggle. The $1/1$ bit toggles all fraction bits together. The $-1$ bit is one at each included position except $V$, the only positive multiple of $V$ in range. At $V$ every difference of floors vanishes, so the program skips that position, which is first in its block.

A block ends at $\lfloor (V(s+1)-1)/(Lu)\rfloor$. Each block contains at least $3R$ remaining positions, checked during the scan. Within the block the filtered increments have period $3R$ with zero total. Indeed shifting by $3L$ preserves the filter and adds the same integer $3LK/b'$ to a floor, with $2L$ eligible pairs. A period thus displays all prefix words of the block, including its initial word. The program carries the word at the remaining length modulo $3R$ into the next block. It may omit positions divisible by 3 from the lookup since they never change the word, and the initial zero word is attained again by the end of the first period. The lookup confirms matches by exact equality.

For each surviving class [a replay](trifetch.cpp) retains **every** matching pair of prefix data (2), now including positions divisible by 3. The endpoint zero is represented by $3R$ and the skipped endpoint $V$ by $V+3R$, with the same cell, residue and word. The replay gives six distinct first-prefix records and 4,320 joint records per class. [Refinement](trilift.py) tries every lift described in §3 with $L=120$. It computes all 63 bits directly using [Euclidean floor sums](audit_transport.py), subtracting the multiples of 3 from each prefix. At the new auxiliary modulus the right side uses the Jacobi symbol in place of the Legendre symbol, valid by the same supplementary laws and quadratic reciprocity. [None of the lifts matches](trilift.txt). This excludes (1) for all primes in the proposed theorem.

The [arithmetic audit](audit_trifast.py) also compares (1)'s real contribution with 9,180 explicit top-level sums, and checks both prefixes on 2,364 transfers for six multipliers including composites. These are [sample checks](audit_trifast.txt). The exhaustive scan, its completeness proof and the arithmetic comparison underlying (1) still need independent review. The general transport gives a finite test for each fixed multiplier. It does not show that any one choice of tests excludes all other multipliers.

## 5. Second calculation by residues alone

The [second verifier](tristaged.cpp) uses no auxiliary modulus. It counts the terms *before* each crossing, replacing the auxiliary block sweep by a direct formula. This also permits an independent check of the refinement. Here $m=3$. We deliberately omit both extra restrictions for $e=1$ in §4, testing all 2,016 classes. Thus this calculation requires only §§1–2 of the [discriminant draft](sqfree.md).

For a fraction $a/b$ include $1/1$ as a separate calculation. For the first prefix set $H=\lfloor aA/q\rfloor$. Start with $\lfloor(Kj+H)/(3b)\rfloor$ at all allowed positions, keeping the height fixed at its final value. For each $i=1,\ldots,H$ and $1\le y<3b$ with $3\nmid y$, $Ky+i\equiv0\bmod 3b$, subtract
$$
 1+\left\lfloor\frac{iq-1-ay}{3ab}\right\rfloor,
$$
the number of positions $j\equiv y\bmod 3b$ before that crossing. Use $q$ modulo $6L$ for this calculation, which suffices since $ab\mid L$.

For the second prefix start with $\lfloor(Kj+I)/b\rfloor$ and subtract for $i=1,\ldots,I$ and the same range of $y$ with $Ky+i\equiv0\bmod b$ the count
$$
 1+\left\lfloor\frac{3ip-ay+v}{3ab}\right\rfloor,
 \qquad v=\lfloor(ei-1)/c\rfloor.
$$
Use the respective $K$ of §2. With $v$ frozen, the correction has zero total modulo two over $2ab$ heights. Pair at distance $ab$ as in §2, now obtaining $2ab$ eligible pairs. Consequently it suffices to tabulate the correction through one period at each frozen value, adjusting the accumulated sum at each multiple of $c$. The final height $I\bmod 2ab$ is known from the fine index modulo $2bL$. Both fixed-height sums have zero total modulo two over $6b$ positions by pairing at distance $3b$, with $2b$ eligible pairs.

Thus for all tests with denominators dividing $D$, it suffices to keep the two coarse cells, both endpoint residues modulo $6D$ and the fine index modulo $2DL$. The $-1$ test also fits these data, since the number counted through $A$ is $A-\lfloor A/3\rfloor-\lfloor A/q\rfloor$, and similarly for $B$. Begin by matching these states for $D=1$, then extend each surviving state in all possible ways at $D=2,4,12,60$ successively. The [counts](tristaged.txt) reproduce precisely the two classes and both totals of 4,320. At $L=120$ the program tests all 2,211,840 lifted states by the same formulas. None survives.

~~~sh
g++ -std=c++17 -O3 tristaged.cpp -o /tmp/tristaged
/tmp/tristaged | diff - tristaged.txt
~~~

## Reproduction

From this directory with GNU C++17, OpenMP, Python 3.10+ and SymPy, keeping assertions enabled, run

~~~sh
g++ -std=c++17 -O3 -fopenmp trifast.cpp -o /tmp/trifast
OMP_NUM_THREADS=3 /tmp/trifast > /tmp/results3 2>&1
diff <(sort /tmp/results3) <(sort trifast.txt)
g++ -std=c++17 -O3 trifetch.cpp -o /tmp/trifetch
python3 -B trilift.py trifast.txt /tmp/trifetch | diff - trilift.txt
python3 -B audit_trifast.py | diff - audit_trifast.txt
~~~

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and computations.
