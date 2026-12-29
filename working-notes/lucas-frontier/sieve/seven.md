# Seven tests for a prime or twice a prime

**Theorem under review.** Suppose $P,Q$ are coprime nonzero integers, $Q\equiv2\pmod4$, $\Delta=P^2-4Q<0$, and the ratio of the roots of $X^2-PX+Q$ has infinite order. Write $U_0=0$, $U_1=1$, $U_{n+2}=PU_{n+1}-QU_n$. For **every prime $p\ge29$**, each of $U_p,U_{2p}$ has a prime factor outside $\Delta$ first appearing there to odd exponent.

**Idea.** A failure would prescribe the parity of a sum of floors up to an unknown cutoff $k$. The same $k$ has to work for every test. We choose five tests to determine $k$ modulo 24. Two more tests can then see whether $k$ lies above $p/4$, but they see it in exactly the same way. Their parities must agree. The prescribed parities are opposite.

Why fractions? A small integer multiplier $r$ in $\lfloor rj/p\rfloor$ introduces a new boundary at every $p/r,2p/r,\ldots$. Instead choose $r$ to represent a small fraction $a/b$ modulo $p$. The numerator controls how many boundaries remain, while the denominator lets us probe residues of $k$. In particular the fractions $1/b$ have **no** interior boundary.

## What a counterexample would imply

Set $h=(p-1)/2$. Write $F_r(k)=\sum_{j=1}^k\lfloor rj/p\rfloor$ and $(-1)^{\lambda_p(r)}=(r/p)$ for the Legendre symbol. From now on all sign identities are modulo two. The [comparison lemma](comparison.md) gives a single $0\le k\le h$ and $e\in\{0,1\}$ such that for every positive odd $r$ prime to $p$,

$$
 F_r(k)=J_p(r)+e\lambda_p(r),\qquad
 (-1)^{J_p(r)}=\left(\frac{2^r-1}{2^p-1}\right).
 \tag{1}
$$

Indeed $\Phi_p(2)=2^p-1\equiv7\bmod8$, so the power of two in the comparison has Jacobi symbol $+1$. The bit $e$ allows for the old prime $p$ and for replacing a suffix by a prefix. Dropping it would exclude a possible case without proof.

## An existing inverse formula

Let $H_v(r)$ be the Jacobi bit with numerator $2^r-1$ and denominator $2^v-1$ for coprime positive $v,r$. Put $H_1(r)=0$. For $v>1$,

$$
 H_v(r)=[\,2(r^{-1}\bmod v)>v\,],
$$

with least nonnegative residues and brackets denoting indicators. This is [Granville, Theorem 4](https://arxiv.org/abs/1212.6306) for $b=3,c=-2$ in his plus-sign convention. Here $\Delta=1$, $b\equiv3\bmod4$, $c\equiv2\bmod4$ and $(c/b)=1$. Granville credits Lenstra with the Mersenne observation.

For completeness, reduce $r$ modulo $v$. For $r=1$ both bits vanish. For $1<r<v$, swapping the exponents flips the Jacobi bit by quadratic reciprocity. The positive inverses $x=r^{-1}\bmod v$, $y=v^{-1}\bmod r$ satisfy $rx+vy=rv+1$ by reduction modulo $rv$ and the bounds on $x,y$. Exactly one of $2x>v$, $2y>r$ holds. Both would give excess at least $(r+v)/2>1$, and if neither held then $rx+vy$ would be at most $rv$. This proves the formula by induction, including $v=2$.

## Five tests locate the cutoff

For a test $a/b$ choose the positive odd lift

$$
 r=(a+cp)/b,\qquad c=(b-a)p^{-1}\bmod 2b .
$$

All our denominators divide 12, so $p^{-1}\equiv p\bmod2b$. The inverse of $r$ modulo $p$ is $(b+tp)/a$ with $t=-bp^{-1}\bmod a$. As $p>2b$, the target $J_p(r)=H_p(r)$ is $[2t\ge a]$. In particular it vanishes at all four $1/b$ and equals one at $2/1$.

Write $A_{c,b}(k)=\sum_{j=1}^k\lfloor cj/b\rfloor$. For $a=1,2$ we have $F_r(k)=A_{c,b}(k)$ because $aj/p<1$ throughout the sum. For even $b$, $A_{c,b}$ has period $2b$ modulo two. Pair terms $b$ apart in any block of $2b$ terms. Each pair differs by $c$ and there are an even number of pairs.

**First determine $k$ modulo four.** At $1/2$ and $2/1$ the Legendre bits agree. Write $u=e\lambda_p(2)$. The required pair is $(u,1+u)$. Meanwhile the two actual sums are $A_{p\bmod4,2}(k)$ and $k(k+1)/2$.

| $p\bmod4$ | $k=0$ | $k=1$ | $k=2$ | $k=3$ |
|---|---|---|---|---|
| 1 | 00 | 01 | 11 | 00 |
| 3 | 00 | 11 | 01 | 00 |

Here the columns are residues modulo four. Only 01 is possible, so $u=0$. Put $\delta=[p\equiv3\bmod4]$. We have $k\equiv p-\delta\bmod4$.

**Lift to eight.** At $1/4$ the Legendre bit vanishes since $4$ is a square. With $c=3p\bmod8$, the two possible residues $p-\delta$ and $p-\delta+4$ give respectively 0 and 1 for $A_{c,4}$. This follows by substituting $p=1,3,5,7\bmod8$, for which $c=3,1,7,5$. Thus $k\equiv p-\delta\bmod8$.

**Lift to 24.** At $1/6$ and $1/12$ the required bits are both $e\lambda_p(3)$ since $e\lambda_p(2)=0$. Put $q=p-\delta$. For the three lifts of $q\bmod8$, the table gives the pair $(A_{c_6,6},A_{c_{12},12})$ with $c_b=(b-1)p\bmod 2b$.

| $p\bmod24$ | $c_6,c_{12}$ | $q$ | $q+8$ | $q+16$ |
|---:|---:|:---:|:---:|:---:|
| 1 | 5, 11 | 00 | 10 | 01 |
| 5 | 1, 7 | 00 | 01 | 01 |
| 7 | 11, 5 | 00 | 01 | 01 |
| 11 | 7, 1 | 00 | 01 | 10 |
| 13 | 5, 23 | 00 | 10 | 01 |
| 17 | 1, 19 | 00 | 01 | 01 |
| 19 | 11, 17 | 00 | 01 | 01 |
| 23 | 7, 13 | 00 | 01 | 10 |

To reproduce a row start both sums at zero, add $\lfloor c_b j/b\rfloor$ at step $j$, and read the three columns at their residues modulo 24. For example, at $p=29$ the cutoffs are $5,13,21$. The sums for $b=6$ are $0,10,30$, and those for $b=12$ are $6,47,125$.

Only the first column has matching bits, and those bits vanish. We have proved

$$
 k\equiv p-\delta\pmod{24},\qquad e\lambda_p(3)=0.
 \tag{2}
$$

## The two remaining tests must disagree

Take $4/1$ and $4/3$. Their Legendre corrections vanish by (2). Their prescribed bits are $[p\equiv1\bmod4]$ and $[p\equiv3\bmod4]$, respectively. We show their actual bits agree.

For $b=1,3$, the perturbation $4j/p$ in $(cj+4j/p)/b$ is less than two. It adds one to the base floor precisely when $j>p/4$ and $cj\equiv-1\bmod b$, equivalently $j\equiv p\bmod b$. Thus

$$
 F_r(k)= A_{c,b}(k)+\#\{p/4<j\le k\mid j\equiv p\bmod b\}.
$$

The two base bits are both one. The first is the triangular sum from $2/1$. For the second, $c=-p\bmod6$ and $A_{c,3}$ has period 12 by pairing terms six apart. For $p\equiv1,5,7,11\bmod12$, the pairs $(c,q\bmod12)$ are $(5,1),(1,5),(5,6),(1,10)$, giving sums $1,3,33,15$.

If $k<p/4$ both corrections vanish. If $k>p/4$, count backwards from $q=p-\delta$ instead of $k$. This changes the counts by multiples of 24 and 8 respectively, since $k\equiv q\bmod24$. At $q$ they are

$$
 p-\delta-\lfloor p/4\rfloor,\qquad
 \lceil p/4\rceil-\delta.
$$

Indeed in the second count write $j=p-3i$, so $\delta\le i<p/4$. Their difference $p-2\lfloor p/4\rfloor-1$ is even. Thus the two actual bits agree in either case, contradicting (1).

## Where the proof stops

At $p=29$ the forced residue is 5. The last two lifts are $33$ and $11$, and both floor sums at $k=5$ are odd. The targets are 1 and 0. At $p=23$, however, $1/12$ and $2/1$ coincide modulo $p$. The inverse 12 is above $p/2$, and $(k,e)=(6,0)$ passes all seven tests. This shows exactly where the bound enters. A surviving cutoff does not imply failure. For instance $P=1,Q=2$ gives $U_{23}=967$, a primitive prime.

[Seven.lean](Seven.lean) checks the finite exclusion directly in a different order, allowing both orientations and both sides of $p/4$ independently. It uses $\lambda_p(r)=F_r(h)$ by Gauss's lemma and stores $p\bmod48$ to recover $h\bmod24$. The illustration shows that enumeration. The proof above needs only the small tables. [The comparison lemma](comparison.md) and the inverse formula are the only inputs to the cutoff argument. Lean has not verified the comparison lemma or the passage from floors to the finite test.

![Remaining patterns in the independent enumeration](seven.svg)

[seven.py](seven.py) reproduces the enumeration. [independent.py](independent.py) compares it with actual integer Jacobi symbols and floors. [check_tables.py](check_tables.py) reads the two printed tables and checks them against direct floors at 10,761 cutoffs, covering every prime from 29 to 499. It also verifies the example at 23. From this directory, with Python 3.10+, SymPy and the built Lean project, run

~~~sh
python3 -B check_tables.py | diff - check_tables.txt
(python3 -B seven.py && python3 -B independent.py) | diff - seven.txt
cd ../../lean
lake env lean ../lucas-frontier/sieve/Seven.lean
~~~

The [fixed-multiple extension](multiples.md) retains the fraction idea. The main new issue is how to compare two tests when an old prime contributes an unknown character. The proof is a draft for independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, implementation and writing.
