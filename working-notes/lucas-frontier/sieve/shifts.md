# A sign obstruction at 113 and a difference test for squarefree indices

**Research draft.** For coprime nonzero integers $P,Q$ with $Q\equiv2\pmod4$ and $P^2<4Q$, set $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime away from $P^2-4Q$ dividing $U_n$ to odd order for the first time at $n$ (it divides no earlier positive-index term).

Let $N$ be odd and squarefree with at least two prime factors. Write $L$ for its largest prime. Choose a prime $p\mid N$ such that
$$
 p=L\quad\text{or}\quad N/L\text{ divides neither } L-1\text{ nor }L+1. \tag{A}
$$
The second option excludes a returning prime. The first lets us account for one.

**Results under (A).** Each condition below gives witnesses at both $N$ and $2N$.

* $p=113$, with **any number of other prime factors**. The same holds at [89 other primes](shifts.txt).
* $N$ has two prime factors and $73\le p\le10000$.
* $N$ has three prime factors and $211\le p\le499$, or it has three prime factors and $p\in\{997,3001\}$.

For instance take $N=3\cdot113\cdot R$ where $R$ is any odd squarefree integer prime to $339$ whose largest prime exceeds 113 and is $2\bmod113$. This gives arbitrarily many prime factors. The largest prime can be chosen last by Dirichlet's theorem.

**Idea.** At 113 one can multiply 32 units to make all real signs positive while leaving the required reference sign negative. No cutoff can do that. At other primes we solve for possible patterns of signs first. Two intervals, even with different step sizes, have very few changes after differencing in both directions.

![Two intervals with different strides leave at most eight marked positions after taking both differences](shifts.svg)

## 1. Project to a single prime

Write $B=N/p$. We use the [lower-field comparison](descent.md#2-what-removing-a-prime-does) and its arithmetic assumptions. Suppose a witness is absent at one of the indices. In the real cyclotomic field of conductor $p$ test
$$
 E_r(\zeta_p^{B^{-1}}),\qquad E_r(z)=z^{(1-r)/2}(1-z^r)/(1-z)
$$
for each positive odd $r$ prime to $p$. Inverses in this note are modulo $p$. Removing the primes of $B$ successively sends the trace of $\zeta_N+\zeta_N^{-1}$ to $(-1)^{\omega(B)}(\zeta_p^{B^{-1}}+\zeta_p^{-B^{-1}})$, since each removed prime occurs once. Thus the reference norm modulo four is the conjugate by $B^{-1}$ of the reference at $p$. The reference bit is
$$
 J(r)=[2(r^{-1}\bmod p)>p].
$$
The relative degree $\varphi(B)$ is even, so a suffix gives the same real bit as its complementary prefix. By (A) there is either no old contribution or it is at $p$, where the unit reduces to $r$ and the only possible extra bit is the Legendre bit. The full sign over the half list is this bit by [the permutation argument](windows.md#1-what-a-missing-witness-would-imply).

Put $h=(p-1)/2$, and identify opposite nonzero residues. Write $S_r(x)=\lfloor rx/p\rfloor+\lfloor x/p\rfloor\bmod2$. This is well-defined on the pairs. In binary arithmetic the required system is
$$
 J(r)=\sum_{x=1}^{h} Y(x) S_r(x) \qquad\text{for all }r. \tag{1}
$$
Here $Y$ consists of the counts modulo two at $\pm x$ of $j/B$ for $1\le j\le k$ coprime to $N$, with an optional all-ones vector. In particular **inconsistency for arbitrary $Y$ suffices**. Without (A), a local symbol at a larger prime could give a different function of $r$.

## 2. A short certificate at 113

Put $p=113$ and take
$$
 X=\{1,2,4,5,6,14,15,16,17,18,23,25,26,27,29,30,
 33,34,35,36,38,40,41,42,43,44,47,48,50,51,53,55\}.
$$
Use an odd representative of each $x$ modulo $p$. Add (1) at $3x$ and $x$ for every $x\in X$. The right side at column $y$ sums $S_3(xy)$ by the product identity for $E_r$. This counts $38\le xy\bmod113\le75$. The 56 counts are all even, ranging from 8 to 14. On the left exactly seven pairs have $J(3x)\ne J(x)$. This is the contradiction. [All counts](audit_shifts.txt). The certificate can be checked just by modular multiplication and inversion.

## 3. Find all possible patterns

Choose an odd primitive root $g$ modulo $p$ and let $i=0,\ldots,h-1$. Set
$$
 S_i=S_g(g^i),\qquad T_i=J(g^{i+1})+J(g^i).
$$
We use $J(g^h)=1$. The sequences of differences repeat with period $h$ since changing the sign complements $J$. Write $S,T$ for the binary polynomials with these coefficients. The adjacent differences of (1) give
$$
 S(Z)\sum_{j=0}^{h-1}Y(g^j)Z^{-j}=T(Z)\pmod{Z^h-1}. \tag{2}
$$
Indeed the coefficient at $i$ on the left sums $Y(g^j)S_{i+j}$. Conversely the differences recover (1) since both sides start at zero at $r=1$ and odd lifts modulo $2p$ are determined by their residues modulo $p$.

Thus $G=\gcd(S,Z^h-1)$ must divide $T$. At 113 with $g=3$, $G=Z^3+Z+1$ and $T$ has remainder $Z+1$. In a consistent case add all multiples of $(Z^h-1)/G$ with multiplier degree below $\deg G$ to a particular solution. This enumerates every possibility even for even $h$.

## 4. Test the shape without choosing endpoints

Extend $Y$ symmetrically to the nonzero residues modulo $p$. The value at zero is free. By inclusion-exclusion over $d\mid B$, the prefix contributes one interval of step $d/B$ per divisor. Indeed remove the positions divisible by each excluded prime modulo two. At divisor $d$ the remaining sum uses indices through $\lfloor k/d\rfloor$ scaled by $d/B$. Full periods cancel in opposite pairs. Fold the remainder $u$ to $\min(u,p-1-u)$. The result is a symmetric interval with zero removed. Choose the free bit at zero to fill all centers and extend the optional constant across zero. All additions here are modulo two.

For a function on the residues write $\Delta_s f(x)=f(x)+f(x-s)$. An interval of step $s$ leaves at most two ones under $\Delta_s$, even across the wrap. Any further difference at most doubles the number. These operators commute and changing a step's sign only translates the output. If there are $b$ intervals and $c$ distinct steps up to sign, applying one difference for each distinct step therefore gives weight at most $b\,2^c$.

* For $B$ prime use $1,s$ with $s=B^{-1}$. The bound is 8.
* For $B$ a product of two primes use $1,s,t,st$ with $s,t$ their inverses. Even including repeated steps the bound is 64.

We allow both values at zero and all nonzero steps $s,t$ up to sign, even those unavailable as actual residues. In the second case we may exchange $s,t$.

## 5. Reproduction and limits

[Exact computation](shifts.py) and [output](shifts.txt). Among 1,209 primes from 73 through 10,000, (2) was inconsistent at 90, unique at 1,042 and consistent with multiple solutions at 77. Over all solutions and steps the least two-difference weight was 24 at 73. In the claimed three-prime range the least four-difference weight was 66 at 211. As a control, 199 gave 62. That weight alone cannot rule out a collision. It does not exhibit one.

[Independent check](audit_shifts.py) and [output](audit_shifts.txt). Direct binary elimination on (1) using all odd representatives and explicit pointwise differences reproduce all solutions and two-difference minima for primes from 73 through 500. The audit also checks the 113 certificate and sample projections with one through three removed primes.

~~~sh
python3 -B shifts.py | diff - shifts.txt
python3 -B audit_shifts.py | diff - audit_shifts.txt
~~~

Use Python 3.10 or later with SymPy. The [earlier descent check](descent.md) already covered the two-prefix test through modulus 3,000. The present method gives a different proof there. The abstract question of a uniform lower bound above eight in the consistent two-interval case is open. The [new transport draft](transport.md) bypasses it for the two-prime Lucas problem. The crude weight bound grows too fast to handle unrestricted support by itself.

This draft concerns [Granville, §7](https://arxiv.org/abs/1212.6306). It awaits independent review and has no end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, implementation and verification.
