# Two growing exponents

**Computer-assisted theorem under review.** Suppose $P,Q$ are coprime nonzero integers with $Q\equiv2\bmod4$ and $\Delta=P^2-4Q<0$. In $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$, each index

$$
 n=3^c p^a\quad\text{or}\quad 2\cdot3^c p^a,\qquad
 p\ge11\text{ prime},\quad a\ge2,\quad c\ge1
$$

has a prime factor of $U_n$ outside $\Delta$ first appearing at $n$ with odd exponent.

The [fixed-multiple search](multiples.md) required a new computation as its multiplier grew. Here we group the cutoff into blocks long enough to capture every prime dividing the index. The length depends on the distinct primes and does not grow with their exponents.

![The same block at three different powers of three, with a fixed prime 11](mixed-digits.svg)

## 1. A test for an arbitrary set of prime divisors

The following reduction explains why a whole family of exponents can be tested at once. Write $N=Mp^a$ with $a\ge2$, $p$ the largest prime of $N$, $p$ odd, $p\nmid M$, and $N$ odd or divisible by four. We take $n=N$, also allowing $n=2N$ when $N$ is odd. Put

$$
 S=\prod_{q\mid M,\ q\ {\rm prime}}q,\qquad D=N/p,\qquad B=pS.
$$

In particular $B\mid D$. For $M=1$ see [the prime-power proof](digits.md). Suppose $M>1$.

**Claim.** If a witness is absent, for some $0\le b\le\lfloor B/2\rfloor$, $0\le d\le(p-1)/2$, the following bit is constant on the even lifts $\ell=2,4,\ldots,2p-2$.

$$
 C_\ell(b,d)=
 \sum_{\substack{1\le j\le b\\(j,S)=1}}
 \left\lfloor\frac{\ell j+d}{p}\right\rfloor
 +\sum_{w\mid S}[\,2(w\ell\bmod p)>p\,]\pmod2.
 \tag{1}
$$

Thus an empty table at $(S,p)$ covers every choice of exponents giving that pair under the stated hypotheses. A nonempty table is inconclusive.

**Proof.** Apply the argument of the [comparison lemma](comparison.md) with $r=1+\ell D$. We specify the changes because its original multiplier bound need not hold. An index prime $q$ different from $p$ cannot divide the norm of the Lucas cyclotomic factor. The order of the reduced root ratio would be divisible by $p^a$ and would divide $q-1$ or $q+1$. The prime 2 is also excluded by $Q$ even. At $p$, the reduced root of unity has order $M$ and $r\equiv1\bmod 2M$, so $E_r$ reduces to one. For a suffix, the full bit vanishes by the permutation argument since $N$ then has two coprime odd factors greater than one.

For the reference symbol expand $\Phi_N(2)$ by Möbius inversion. Its Mersenne terms have exponents $N/w$ and $D/w$ for $w\mid S$. All are at least $p$, so the Jacobi bits from the power of two vanish. The test is 1 modulo $D/w$. Modulo $N/w$ its inverse is $1-\ell D$ since $N\mid D^2$. The least positive representative is $1+(p-(w\ell\bmod p))D/w$. As $D/w\ge p$, its upper-half bit is $[2(w\ell\bmod p)\le p]$. Switching every bit to its complement contributes a constant, which does not affect the test.

The original cutoff $0\le k<N/2$ enters through

$$
 \left\lfloor rj/N\right\rfloor
   =\left\lfloor(\ell j+\lfloor j/D\rfloor)/p\right\rfloor.
$$

On a block of $B$ consecutive integers starting at a multiple of $B$, the inner floor is constant. Translating by $B$ adds $\ell S$ to the outer quotient, an even number. In a full block each nonzero residue modulo $p$ occurs $\varphi(S)$ times among the units by the Chinese remainder theorem. For $0\le d'<p$ the sum of $\lfloor(\ell u+d')/p\rfloor$ over $1\le u<p$ has constant parity by [complete-block cancellation](digits.md#2-how-to-make-the-middle-digits-disappear). Consequently every full block contributes a bit independent of $\ell$.

Only $d=\lfloor k/D\rfloor$ and $b=k\bmod B$ now matter. In the last block a multiple of $p$ contributes an even quotient and may be included, giving precisely the first sum in (1). If $b>B/2$, take the complement in $1,\ldots,B-1$ and substitute $j\mapsto B-j$. This replaces $b$ by $B-1-b$ and $\ell$ by $2p-\ell$, up to a bit independent of $\ell$. Negation flips each target bit. This proves the claim.

## 2. Uniform elimination for $S=3$

Set $M=3^c$. At $p=11,13,17,19,23,29$ direct enumeration of (1) leaves no pair. We need a finite argument for arbitrarily large $p$. Let $p\ge31$, write $x=b/p$, $y=d/p$ and use all reduced fractions $a/v$ with $1\le |a|,v\le5$. Some final fractions will be unnecessary. Take

$$
 c_0=-ap^{-1}\bmod 2v,\qquad \ell=(a+c_0p)/v.
$$

This integer is even. Adding $2p$ to $\ell$ does not change (1). For $w=1,3$ put $z=wc_0\bmod v$. Because $p>2w|a|$, the target bit for $w$ is one precisely when $2z>v$, or $2z=v$ and $a>0$, or $z=0$ and $a<0$. These three cases include wrapping around zero.

The floor sum starts with $\sum_{j\le b,\,3\nmid j}\lfloor c_0j/v\rfloor$. Its parity has period $12v$ in $b$, since shifting by $6v$ preserves divisibility by three and adds $6c_0$ to each quotient. We give the correction explicitly to distinguish the strict and weak inequalities.

Put $I=\lfloor ax+vy\rfloor$ and $J=\lfloor vy\rfloor$. For each integer $i$ to be counted let $s=ip a^{-1}\bmod v$ and define

$$
 C_i(T)=\sum_{\substack{0\le t<3v\\t\equiv s\bmod v\\3\nmid t}}
 \left\lfloor\frac{T-t}{3v}\right\rfloor.
$$

Then $C_i(U)-C_i(L)$ counts the allowed $L<j\le U$ in the class $s$. For $v=1$ take $s=0$. At each $j$ the change in the base floor counts positive $i\le(aj+vd)/p$ with $i\equiv-c_0j\bmod v$, and subtracts nonpositive $i>(aj+vd)/p$ in that class. The congruence is equivalent to $j\equiv s\bmod v$.

* For $a>0$, use $i=1,\ldots,I$. Add $C_i(b)-C_i(L)$ where $L=0$ for $i\le J$ and $L=\lfloor(ip-vd-1)/a\rfloor$ otherwise. The minus one counts equality at the upper crossing.
* For $a<0$, write $T_i=\lfloor(vd-ip)/(-a)\rfloor$. For $1\le i\le J$ add $C_i(b)-C_i(0)$ if $i\le I$ and $C_i(T_i)-C_i(0)$ otherwise. If $I<0$, also subtract $C_i(b)-C_i(T_i)$ for $I<i\le0$.

These formulas use only $I,J$ and

$$
 p\bmod 6|a|v,\qquad b\bmod 12v,\qquad d\bmod 6|a|.
$$

Indeed changes by the displayed periods preserve all residue classes and shift each nonconstant endpoint inside $C_i$ by a multiple of $6v$. The branches use $I,J$ from the actual region, not values recomputed from residue representatives.

## 3. Certifying that every possibility is included

Start with the rectangle $0\le x\le3/2$, $0\le y\le1/2$ and try each possible constant in (1). For each test the [verifier](mixed_digits.py) intersects each current polygon with the strips for $J$ and $I$, using rational arithmetic. It takes the least common multiple with each new modulus and tries every lift of the previous residues, keeping $p$ coprime to its modulus. All prime factors of those moduli are at most 5. It keeps a row precisely when the computed answer matches the chosen constant.

**Why we can work with open strips.** All affine forms have strictly positive coefficient of $y$. Increase $y$ by a sufficiently small positive amount, preserving every floor including exact integer values. This is possible since $d/p<1/2$ and there are finitely many tests. If $x=0$, move it a still smaller distance into the rectangle. The right edge is unattainable since $3p$ is odd. Every actual pair therefore has a representative in the interior of a cell. Each cut retains the closure of every positive-area piece, by scanning polygon edges and inserting crossings in order. At every split the code checks that the output vertices lie in the stated strips, each output has positive area and the areas sum to the input area exactly. Keeping closures can carry extra boundary points but loses no actual pair.

An actual solution would survive at every step. These are counts from the [full log](mixed_digits.txt). They may increase as moduli are refined.

| Last fraction processed | Residue moduli for $p,b,d$ | Remaining rows |
|---|---|---:|
| $-1$ | 6, 12, 6 | 320 |
| $-1/2$ | 12, 24, 12 | 2,272 |
| $-2/3$ | 36, 72, 36 | 7,884 |
| $-3/4$ | 72, 144, 72 | 6,828 |
| $-2/5$ | 360, 720, 360 | 216 |
| $3/5$ | 360, 720, 360 | 0 |

This contradiction proves the claimed exclusion subject to the computer verification.

## 4. Why the same test cannot settle powers of two times odd prime powers

For $S=2$ and every odd prime $p\ge5$, **all** the bits (1) agree at
$$
 d=h=(p-1)/2,\qquad b=p-4.
$$
For $N=2^c p^a$ with $c,a\ge2$, this is even attained by a cutoff $k=hD+b<N/2$ in the search range. It need not be the cutoff of any particular Lucas sequence.

To see the obstruction, write $g(j)=\lfloor(\ell j+h)/p\rfloor\bmod2$. This is the parity of the nearest integer to $\ell j/p$. Since $\ell$ is even, it is also the parity of the centered remainder $\ell j-p\lfloor(\ell j+h)/p\rfloor$. In particular $g(p-j)=g(j)$. The odd integers $1,3,\ldots,p-2$ represent the nonzero residues modulo sign. Multiplication by $\ell$ permutes those pairs, so the absolute centered remainders on this list are precisely $1,\ldots,h$. The full sum of $g$ is constant.

The cutoff $p-4$ omits just $p-2$, contributing the change $g(2)$. For $x=(\ell\bmod p)/p$, this is $[1/4<x<3/4]$. But this middle-half indicator is exactly $[x>1/2]+[\{2x\}>1/2]$ modulo two, the two target terms in (1). They cancel for every lift. The [half-step argument](half-step.md) now overcomes this obstruction by pairing each unit with one shifted by $N/2$.

For $S=3$ and $p=7$, $(d,b)=(0,2)$ also gives a constant bit by substitution. Neither obstruction implies an exceptional Lucas sequence. The method further requires a repeated prime because it uses $N\mid D^2$. In particular it leaves squarefree indices untouched.

## Reproduction and audit

Run from this directory using Python 3.10+. The first command is the proof computation, using the standard library. The second uses SymPy.

~~~sh
python3 -B mixed_digits.py | diff - mixed_digits.txt
python3 -B audit_mixed.py | diff - audit_mixed.txt
~~~

The [audit](audit_mixed.py) checks the reduction against Jacobi symbols of actual cyclotomic values, then compares the fraction formulas against direct floors for every digit pair at primes from 31 through 139. See [results](audit_mixed.txt). It shares the verifier's fraction list and formula evaluator, and does not verify the polygon search independently. No Lean proof of this extension is claimed.

The underlying question is [Granville's, §7](https://arxiv.org/abs/1212.6306). This research draft awaits independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, implementation and writing.
