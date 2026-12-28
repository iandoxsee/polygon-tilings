# An odd-index theorem for even first coefficients

A [subsequent proof draft](all-odd.md) removes the extra conditions on odd indices. The independent approach here gives checkable subfamilies.

This research note uses the [integral matrix reciprocity theorem](../../lean/FirstPrimes/GlobalQR.lean) in the Lean project. The symbol identity in Section 2 is now also available as [QuarterLaw.split_law](../../lean/FirstPrimes/QuarterLaw.lean), with the second sign expressed by the trace recurrence. The full application below is a mathematical argument for independent review. It has not itself been formalized.

Let $P,H$ be coprime integers, $4\mid P$, $H$ odd, $|P|>2|H|$. Set

$$
U_0=0,\quad U_1=1,\quad U_{n+2}=PU_{n+1}-H^2U_n.
$$

A witness at $m$ means a prime outside $P^2-4H^2$ that occurs for the first time at positive index $m$ and divides $U_m$ to an odd exponent.

**Claim.** Every odd $m\ge5$ has a witness if at least one of these conditions holds.

1. The product of the distinct prime factors of $m$ is at most 100,000, or all prime divisors of $m$ are at most 23. This part uses the small integer certificate below. Exponents and coefficients are unbounded.
2. $9\mid m$, and no prime dividing $m$ other than 3 is congruent to $\pm1$ modulo $3^{v_3(m)}$.
3. Some prime $p\mid m$ has $p=2L+1$ with $L$ an odd prime, and $2$ has even order modulo $L$. No other prime divisor of $m$ is congruent to $\pm1$ modulo $p$. In particular this applies whenever the largest prime divisor is such a $p$, including $7,11,23,59,83,107$.
4. $m$ is a power of a prime congruent to $5\bmod 8$.

These conditions are sufficient. The argument does not cover all odd indices or address arbitrary even indices. It does not prove the eventual conjecture for this family.

For example, the sequence $U_{n+2}=4U_{n+1}-U_n$ begins $0,1,4,15,56,209,780,2911$. At $m=5$, the prime 11 first appears to exponent one. At $m=7$ the same holds for 71. The odd-index criterion applies to every $3^a 5^b 7^c\ge5$ in this sequence and throughout the coefficient family.

## 1. Separating the two signs

We may take $P>0$ by the alternating sign change and $H\equiv1\pmod4$ by choosing its sign. For odd $d>1$ write $G_d=(\mathbb Z/d)^\times/\{\pm1\}$, represented by $0<j<d/2$ coprime to $d$. Put $\xi_{d,j}=2\cos(2\pi j/d)$ and

$$
B_d^\pm=\prod_{j\in G_d}(P\pm H\xi_{d,j}).
$$

These are positive integer norms. The polynomial $U_m$ in $P$ is monic of degree $m-1$ with roots $2H\cos(\pi j/m)$ for $1\le j<m$, by the sine addition law. Pairing $j$ with $m-j$ for odd $m$, then sorting the even $j$ by the order of the associated root of unity, gives

$$
U_m=\prod_{d\mid m,\ d>1} B_d^-B_d^+.
$$

Let $B=B_m^-$. It is coprime to $H$ and odd. Indeed $\xi=\zeta+\zeta^{-1}$ for a primitive $m$th root of unity $\zeta$ is a unit, since $1+\zeta^2=(1-\zeta^4)/(1-\zeta^2)$ has norm one in the full cyclotomic field. Thus $B$ reduces to a unit modulo 2.

For an odd prime $l\mid B$, reduce the factorization at a place over $l$. For some primitive $m$th root, its reduction $z$ satisfies

$$
z+z^{-1}=P/H,\qquad \operatorname{ord}(z)=r=m/l^{v_l(m)}.
$$

The order follows because the $l$-part disappears in characteristic $l$ and distinct roots of unity of order prime to $l$ remain distinct. The roots of the recurrence reduce to $Hz,Hz^{-1}$. If $r>1$, they are distinct and the first index of $l$ is $r$, since $r$ is odd and $z^2$ has order $r$. If $r=1$, the prime divides the discriminant. In all cases $r\mid l-1$ or $r\mid l+1$ by Frobenius.

When $l\nmid m$, it is therefore primitive. It divides neither the factors at proper divisors of $m$ nor $B_m^+$, since the roots giving the opposite trace would be $-z,-z^{-1}$ of order $2m$. Its valuation in $U_m$ equals its valuation in $B$. When $l\mid m$, the divisibility $r\mid l\pm1$ forces $l$ to be the largest prime $q$ of $m$, since an odd prime factor of $l\pm1$ is smaller than $l$.

Consequently if there is no witness, $B$ is a square or $q$ times a square. The second case requires $r=m/q^{v_q(m)}$ to divide $q-1$ or $q+1$.

## 2. The quarter interval

Define $S_m(j)=[j<m/4]$ on the chosen representatives. For $y\in G_m$ let

$$
C_m(y)=\sum_{j\in G_m} S_m(j)(1-S_m(yj))\pmod2.
$$

For $t$ with $Ht\equiv P\bmod B$, write $V_y(X)$ for the polynomial with $V_0=2,V_1=X,V_{k+2}=XV_{k+1}-V_k$. Use a positive representative for $y$. Then

$$
\left(\frac{V_y(t)}B\right)=(-1)^{C_m(y)}.
$$

To see this, take the trace model of [TracePlaces](../../lean/FirstPrimes/TracePlaces.lean) and apply [GlobalQR.global](../../lean/FirstPrimes/GlobalQR.lean) with linear coefficients $(b,v)=(P,-H)$ and $(c,u)=(0,-1)$. The forms agree modulo four and the first is positive at every embedding. The reference $-\xi$ is a unit, so its denominator is one. The polynomial $V_y$ has unit norm because $V_y(\xi_{m,j})=\xi_{m,yj}$ permutes the traces. The reference is negative exactly on the first quarter and the polynomial exactly on its complement after multiplication by $y$. This is the displayed sign. Equivalently, the sine ratio with parameters $2y,m+2$ gives $\sin(2\pi yj+4\pi yj/m)/\sin(2\pi yj/m)=2\cos(2\pi yj/m)$, with no extra sign. The polynomial calculation avoids choosing any lifts of the ratio.

The symbol never vanishes. At every prime divisor $l$ of $B$ its numerator reduces to $z^y+z^{-y}$ with $z$ of odd order, hence is nonzero. In the absence of a witness the entire bit function must therefore be zero or depend only on $y\bmod r$ up to sign, by the preceding order calculation at $q$. When $r=1$ this means constant. Also $C_m(1)=0$.

## 3. Passing to smaller levels

For a divisor $d>1$ of $m$, push functions from $G_m$ to $G_d$ by summing modulo two over the fibers. First consider $d$ having the same prime support. The push of $S_m$ is $S_d$. For $0<i<d/2$ each lift up to sign has exactly one representative congruent to $i\bmod d$. Write $m/d=4h\pm1$. Count the integers $k$ with $|i+kd|<m/4$. The count is $2h+S_d(i)$ in the plus case and $2h-S_d(i)$ in the minus case. All lifts are units. The fiber size is odd, so the complement pushes to the complement.

More generally put $A$ equal to the push of $S_m$. By inclusion-exclusion on the missing primes and the same count,

$$
A=\prod_{l\mid m,\ l\nmid d}(1+T_l)S_d,\qquad (T_lf)(x)=f(l^{-1}x),
$$

where the product runs over distinct primes. Indeed, requiring divisibility by a product $b$ of missing primes replaces $m$ by $m/b$ and $i$ by $b^{-1}i\bmod d$ when counting all lifts, before imposing coprimality.

Summing the correlation over a fiber gives the correlation of the two pushed functions, by grouping pairs $(j,yj)$ according to their images. Hence with unchanged support the push of $C_m$ equals $C_d$. In general it equals a constant plus $\sum_{x\in G_d}A(x)A(yx)$.

Take $d=\operatorname{rad}(m)>3$ and $q$ its largest prime. If $C_m$ factors through $G_r$, its push factors through $G_{d/q}$, interpreting level one as the trivial group. Indeed the kernel of reduction to $G_r$ maps onto the kernel of $G_d\to G_{d/q}$ by the Chinese remainder theorem. Also $r\mid q\pm1$ implies $d/q\mid q\pm1$ with the same sign.

The [integer certificate](verify.cpp) finds, for every odd $5\le d\le 100000$, a unit $y$ with $C_d(y)=1$. When $d/q\mid q\pm1$ at squarefree $d$ it additionally requires $y\equiv\pm1\bmod d/q$. The test therefore contradicts the failure condition. The certificate also checks the 13 larger divisors of $3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19$. The largest prime 23 falls under condition 3. The remaining radical 3 uses $d=9$ and $C_9(2)=1$.

## 4. Infinite criteria without enumeration

For $d=p^a\mid m$ a power of one prime, failure forces the pushed bit to be constant. If $p=q$, the bit is already independent of the $p$ component and the kernel argument gives constancy. If $p\ne q$ and $q$ occurs to odd valuation in $B$, the bit depends only on $y\bmod r$. The fiber over $G_d$ then groups into sets of size $\varphi(q^{v_q(m)})$, even, by first reducing to $G_r$. The push vanishes.

Suppose $G_d$ is cyclic of odd order $D>1$ and $2^k\equiv-1\pmod D$ for some $k$. For any nontrivial character $\chi$ over the algebraic closure of $\mathbb F_2$, the transform of the pushed bit is

$$
\widehat A(\chi)\widehat A(\chi^{-1})=\widehat A(\chi)^{1+2^k},\qquad
\widehat A(\chi)=\sum_x A(x)\chi(x).
$$

The constant drops out. Thus a single nonzero coefficient suffices. A faithful character with $\widehat S_d(\chi)\ne0$ works whenever the missing primes are all nonidentity in $G_d$, by the product formula for $A$.

For $d=3^a$ with $a\ge2$, $D=3^{a-1}$ and $2^{3^{a-2}}\equiv-1\bmod D$ by successive cubing. The quarter indicator does not descend to $G_{d/3}$, since its values at $1$ and $1+d/3$ differ. Therefore some faithful component is nonzero. Otherwise all nonzero Fourier components factor through the quotient and Fourier inversion, valid in odd order, would force descent. This proves condition 2.

For $d=p=2L+1$ as in condition 3, $D=L$. Every nontrivial character is faithful, and $S_d$ is nonconstant. The even order condition gives the required power of two by taking half the order. This proves condition 3.

Finally for $m=p^a$ and $p\equiv5\bmod8$, push to $d=p$. Both $\lfloor p/4\rfloor$ and $(p-1)/2-\lfloor p/4\rfloor$ are odd. Their product counts $\sum_y C_p(y)$ modulo two. Thus $C_p$ cannot vanish identically and $C_p(1)=0$, proving condition 4.

## Reproduction

Run the following commands from this directory with C++17 and Python 3.10 or later.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra verify.cpp -o verify
./verify
python3 check.py
~~~

The [certificate log](verify.txt) records 50,011 levels. The program works directly with integer representatives and comparisons. The residue is advanced by addition with at most one subtraction, avoiding any large product. The [separate sequence test](check.py) checks all odd indices 5 through 121 at 62 coprime coefficient pairs. It computes the two signed factors by Lucas recurrences and divisor inversion, removes every earlier prime by repeated gcd, checks a surviving nonsquare in the selected factor with no overlap with its complement, and cross-checks all 93,558 individual [symbol values](check.txt). The latter checks are supplementary.

## Review status

The matrix comparison is previously formalized. The splitting, congruence and correlation arguments here are new working calculations requiring independent review. No priority claim is made. The wider Lucas project used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematical exploration, writing and verification.
