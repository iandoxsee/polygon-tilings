# Seven tests for a prime or twice a prime

**Proposed theorem for independent review.** Suppose $P,Q$ are coprime nonzero integers, $Q\equiv2\pmod4$, $\Delta=P^2-4Q<0$, and the ratio of the roots of $X^2-PX+Q$ has infinite order. Write $U_0=0$, $U_1=1$, $U_{n+2}=P U_{n+1}-Q U_n$. For **every prime $p\ge29$**, each of $U_p,U_{2p}$ has a prime factor outside $\Delta$ first appearing there to odd exponent. The coefficients are unbounded. See also [the extension to fixed multiples](multiples.md).

The previous [exceptional-set estimate](individual.md) leaves open infinitely many primes. The new idea is to choose tests as **fractions modulo the index**. A single cutoff must give seven prescribed parities. The position of that cutoff relative to one quarter and its residue modulo 24 suffice.

![Remaining parity patterns after each test](seven.svg)

## The input from reciprocity

Let $F(v,k,r)=\sum_{j=1}^k\lfloor rj/v\rfloor$. By [the comparison at one index, §1](individual.md), failure at either index would give a single integer $0\le k\le h=(p-1)/2$ and a single $e\in\{0,1\}$ such that for every positive odd $r$ prime to $p$,

$$
 F(p,k,r)+eF(p,h,r)\equiv J_p(r)\pmod 2,\qquad
 (-1)^{J_p(r)}=\left(\frac{2^r-1}{2^p-1}\right).
$$

The full sum accounts for a possible suffix instead of a prefix and for the possible old prime $p$. Indeed the unit $E_r$ in that comparison reduces to $r$ above $p$, giving a possible Legendre bit. In the full sum, write $rj$ modulo $p$ as $\pm j'$ with $1\le j'\le h$. Modulo two the floor equals $j-j'$ plus the sign-change bit, since $p,r$ are odd. The $j'$ permute the representatives, so Gauss's lemma gives exactly that Legendre bit.

## An existing inverse formula

For $v>1$ coprime to $r$, the Jacobi bit with denominator $2^v-1$ and numerator $2^r-1$ is
$$
 H_v(r)=[\,2(r^{-1}\bmod v)>v\,].
$$
Use least nonnegative residues and put $H_1=0$. This is [Granville, Theorem 4](https://arxiv.org/abs/1212.6306) for the Mersenne sequence, an observation credited there to Lenstra. To see it directly, reduce $r$ modulo $v$. For $r=1$ both sides are zero. For $1<r<v$, quadratic reciprocity interchanges the exponents and flips the bit since both Mersenne numbers are $3\bmod4$. The positive inverses $x=r^{-1}\bmod v$, $y=v^{-1}\bmod r$ satisfy $rx+vy=rv+1$. Exactly one of $2x>v$, $2y>r$ holds, since if both held the excess would be at least $(r+v)/2>1$. This gives induction.

## Seven fractions

Take $(a,b)=(1,2),(1,4),(1,6),(1,12),(2,1),(4,1),(4,3)$. Use $r=(a+cp)/b$ with $c=(b-a)p^{-1}\bmod 2b$. Then $r$ is odd. The inverse of $r$ modulo $p$ is $(b+tp)/a$ with $t=-bp^{-1}\bmod a$. Since $p>2b$, the required bit is $[2t\ge a]$. This is zero for $a=1$, one for $a=2$ and $[p\bmod4=b]$ for $a=4$.

For $j\le h$, write $rj/p=cj/b+aj/(bp)$. The second term changes the floor only when $a=4$, $4j>p$ and $4j\equiv p\pmod b$. For $a=4$, $b=1$ or $3$, so this last condition is $j\equiv y=p\bmod b$. Hence the prefix is given by

$$
 \sum_{j=1}^k\left\lfloor\frac{cj}{b}\right\rfloor+
 [a=4][4k>p]\left(
 \left\lfloor\frac{k-y}{b}\right\rfloor-
 \left\lfloor\frac{p-4y}{4b}\right\rfloor\right).
$$

The first sum modulo two has period 24 in $k$. In any 24 consecutive terms, pair terms 12 apart. The difference in each of the 12 pairs is $12c/b$. Also $p^{-1}\equiv p\bmod 2b$ since $p^2\equiv1\bmod24$. The correction bit depends only on $p\bmod48$, $k\bmod24$ and $[4k>p]$. In the full sum one takes $k\bmod24=\lfloor(p\bmod48)/2\rfloor$ and sets the latter bit to one. These are independent inputs even when the residue of $p$ is small.

The resulting $16\cdot24\cdot2\cdot2=1536$ patterns include all possibilities. The seven tests leave respectively **960, 672, 480, 368, 40, 20, 0**. This contradiction proves the proposed result subject to the written reduction.

## Verification boundary

[Seven.lean](Seven.lean) proves the finite exclusion for every tuple by kernel reduction. In the correction it shifts both floors by one to avoid natural subtraction and adds them modulo two. The arithmetic passage to this table remains a written proof. [seven.py](seven.py) computes the table, and [independent.py](independent.py) uses actual primes, direct floors and Jacobi symbols on integers for 13,832 comparisons. The latter is a cross-check. Run from this directory with Python 3.10+, SymPy, and the built project under working-notes/lean.

~~~sh
(python3 -B seven.py && python3 -B independent.py) | diff - seven.txt
cd ../../lean
lake env lean ../lucas-frontier/sieve/Seven.lean
~~~

The kernel axiom report for SevenFractions.exclusion lists propext and Quot.sound. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, implementation and write-up.
