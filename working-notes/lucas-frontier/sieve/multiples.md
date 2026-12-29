# Fixed multiples of primes for complex roots

**Computer-assisted theorem under review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$, $P^2<4Q$ and nontorsion characteristic-root ratio. For $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$, every index

$$
 n=Mp,\qquad p\ge29\text{ prime},\qquad M\in\{1,2,\ldots,14,18,22,26\}
$$

has a prime outside $P^2-4Q$ first appearing at $n$ with odd exponent.

The [seven tests](seven.md) prove this for $M=1,2$. What breaks for larger multipliers? An old prime can contribute an unknown sign. At a prime index Gauss's lemma identifies that sign. Here we can avoid calculating it. **Two tests with the same residue modulo the smaller level must give the same answer.** Enough such coincidences rule out every cutoff.

## 1. What must be consistent

Put $m=M/2$ if $M\equiv2\bmod4$ and $m=M$ otherwise. Put $N=mp$. Thus $m>1$ in the remaining cases. Since $p>M+1$, the [comparison lemma](comparison.md) applies. Under failure, for one integer $0\le k<N/2$ we would have, for every positive odd $r$ coprime to $N$,

$$
 \underbrace{\sum_{\substack{1\le j\le k\\(j,N)=1}}\lfloor rj/N\rfloor}_{S_N(k,r)}
 + J_N(r)=L(r)\pmod2,\qquad
 (-1)^{J_N(r)}=\left(\frac{2^{(1-r)/2}(2^r-1)}{\Phi_N(2)}\right).
 \tag{1}
$$

Here $L$ depends only on $r\bmod 2m$, and $L(1)=0$. For example when $M=6$ we have $m=3$. The only classes are $1,5\bmod6$. Every test in the first class must give zero, and every test in the second must give the same bit. At $p=29$, the fractions $2/1$ and $1/2$ give odd lifts $89,131$ modulo $87$. Both are $5\bmod6$. Any cutoff giving different answers to those tests is impossible.

For $m=12$ we also use $L(12-r)=L(r)$ and $L(r+12)=L(r)+s$, with one unknown bit $s$. The verification tries both values. No other constraints are imposed on the old prime.

## 2. Separate the fixed and growing parts

Write $z=k/N$ and $F(v,K,r)=\sum_{j=1}^{K}\lfloor rj/v\rfloor$. Let $H_v(r)$ be the [Mersenne inverse bit](seven.md#an-existing-inverse-formula). For each squarefree $w\mid m$ set $t=m/w$. The left side of (1) equals the sum over these $w$, modulo two, of

$$
 F(tp,\lfloor k/w\rfloor,r)+F(t,\lfloor tz\rfloor,r)
 +H_{tp}(r)+H_t(r)+[t=2]\,(r-1)/2.
 \tag{2}
$$

To see why the same divisors occur twice, expand the coprimality indicator in $S_N$ by Möbius inversion and write $\Phi_N(2)=\prod_{d\mid N}(2^{N/d}-1)^{\mu(d)}$. The only contributing divisors are $d=w,wp$. For the Jacobi symbol move factors of negative exponent across the identity before using multiplicativity. All are coprime to the numerator, and signs of Möbius coefficients disappear modulo two. The power of two in $J_N$ matters only for $2^2-1=3$, since the denominators at exponents 1 and at least 3 are respectively 1 and $7\bmod8$. This gives the last term in (2).

Choose all positive reduced fractions $a/b$ with height $\max(a,b)\le H$ and $(ab,m)=1$, except $1/1$. We need

$$
 p>H,\qquad tp>2H\quad\text{for every squarefree }w\mid m,\ t=m/w.
 \tag{3}
$$

For odd $N$, take the odd lift of $a/b\bmod N$. For even $N$, take $a/b\bmod2N$ directly. This determines $r\bmod2m$. The terms at $t$ in (2) therefore depend only on the fraction and $\lfloor tz\rfloor$.

## 3. Compute a test using small residues

Put $v=tp$ and $K=\lfloor k/w\rfloor=\lfloor vz\rfloor$. For the inverse bit, take $u=-bv^{-1}\bmod a$. The inverse of $r$ modulo $v$ is $(b+uv)/a$. Since $v>2b$, $H_v(r)=[2u\ge a]$.

For the floor sum write $r\equiv(a+cv)/b\bmod2v$, where the quotient is integral. For odd $v$ take $c=(b-a)v^{-1}\bmod2b$. For even $v$ take the unique even $c\bmod2b$ solving $cv\equiv-a\bmod b$. Here $a,b$ are odd. Substituting this representative into $F$ changes each floor by an even integer.

The term $cj/b$ gives a periodic base sum. We must also count the integers crossed upon adding $aj/(bv)$. At position $j$ these correspond to positive integers $i\le aj/v$ with $i\equiv-cj\bmod b$. Since $cv\equiv-a\bmod b$, this says $j\equiv y_i=iv a^{-1}\bmod b$. Also $aj=iv$ cannot occur for $0<j<v$ by coprimality. The correction for $i$ thus counts one residue class on $iv/a<j\le K$. In particular

$$
 F(v,K,r)\equiv\sum_{j=1}^K\left\lfloor cj/b\right\rfloor+
 \sum_{i=1}^{\lfloor az\rfloor}
 \left(\left\lfloor\frac{K-y_i}{b}\right\rfloor-
 \left\lfloor\frac{iv-a y_i}{ab}\right\rfloor\right)\pmod2.
 \tag{4}
$$

The upper bound is safe even if $K<iv/a\le vz$, since then $iv/a<K+1$ and the two floors agree. For $b=1$ use $y_i=0$.

The base sum has period $4b$ modulo two by pairing terms $2b$ apart. Changing $p$ by a multiple of $2ab$ keeps $c,u,y_i$ fixed and changes the last floor by an even integer. Changing $k$ by a multiple of $4bm$ changes $K$ by a multiple of $4b$. Thus the whole test needs only $p\bmod 2ab$, $k\bmod4bm$, and the interval containing $z$ cut at fractions of denominators $m,a$. In this statement the residue and interval data are separate inputs.

## 4. Why the finite search is exhaustive

The [verifier](multiples.py) records residues of $p,k$, a left-closed, right-open interval in $[0,1/2)$, and the values of $L$ forced so far. Initially the moduli are $1,m$, the intervals are cut at multiples of $1/m$, and only $L(1)=0$ is prescribed. For $m=12$ there are two initial copies indexed by $s$.

At each height $h\ge2$ coprime to $m$ it performs three operations.

1. Split intervals at multiples of $1/h$. Replace the two moduli by their least common multiples with $2h$ and $4hm$, respectively. Keep every residue lift with $p$ a unit modulo the new modulus. This is necessary since $p$ is prime and $p>H$. For each reduced $a/b$ seen so far, $(a,b)=1$ ensures that the first modulus is divisible by $2ab$.
2. Compute (2) for every fraction of height $h$, using (4). Record the answer against the class of $r$ modulo $2m$. When $m=12$, first reduce to the first half modulo 12 using the two relations in §1, adjusting by $s$ when the class modulo 24 exceeds 12.
3. Reject a row only when a required answer contradicts one already recorded.

An actual failure would determine an initial row and an allowed lift at every subsequent height. Each test would return the same value as the actual $L$ by (1)–(4). Thus the row could never be rejected. The verifier allows residues and intervals that may be mutually unrealizable, which can only leave additional rows.

| $m$ | Multipliers $M$ | Final height $H$ | Minimum $t$ | Remaining rows |
|---:|:---|---:|---:|---:|
| 3 | 3, 6 | 5 | 1 | 0 |
| 4 | 4 | 7 | 2 | 0 |
| 5 | 5, 10 | 4 | 1 | 0 |
| 7 | 7, 14 | 5 | 1 | 0 |
| 8 | 8 | 11 | 4 | 0 |
| 9 | 9, 18 | 7 | 3 | 0 |
| 11 | 11, 22 | 7 | 1 | 0 |
| 12 | 12 | 19 | 2 | 0 |
| 13 | 13, 26 | 7 | 1 | 0 |

All rows satisfy (3) from $p=29$ onward. In particular, when $m=12$ removing a squarefree divisor always leaves a factor of two, so $tp\ge58>38$. There are no separate boundary cases. The empty final lists contradict the existence of a failure.

## Reproduction and scope

The first command is the computation used in the proof. Use Python 3.10+ with assertions enabled. The two supplementary checks require SymPy.

~~~sh
python3 -B multiples.py | diff - multiples.txt
python3 -B audit_multiples.py | diff - audit_multiples.txt
python3 -B boundary.py | diff - boundary.txt
~~~

The [audit](audit_multiples.py) compares (2)–(4) with integer Jacobi symbols and direct floor sums at every cutoff for twelve sample primes per row, including $29,31,37$ for $m=12$. These 600,504 comparisons share the fraction generator. The [separate check](boundary.py) tests the three smallest primes at $m=12$ directly with $r\equiv1\bmod24$. Neither check certifies the search or the arithmetic lemma. There is no Lean proof of this extension.

For a new multiplier one can repeat the test. A nonempty list would prove nothing either way. The present argument gives no bound on the height needed as $m$ grows. These 17 families together have density zero among all integers and leave [Granville's eventual assertion](https://arxiv.org/abs/1212.6306) open for these coefficients.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, proofs and checks.
