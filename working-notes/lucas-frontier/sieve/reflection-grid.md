# Completing any support and checking reflection by floor sums

**Proof draft.** The [reflection test](paired-support.md) applies to the square class of a doubling ratio in a real cyclotomic field. Two questions are different. If we can append one prime to a prescribed support, can we always make the ratio nonsquare? Yes, even from a short list of residue classes. Does the row already fail reflection on every composite squarefree support prime to six? That remains open. We give a fast exact calculation and a finite check.

![A grid pairing two classes at three for each exponent of 13.](reflection-grid.svg)

## 1. A prime from a common list

Let $M>1$ be squarefree and prime to six. Put
$$
 w_\ell=2^{v_2(\ell^2-1)-3},\qquad W=\sum_{\ell\mid M,\ \ell\ \mathrm{prime}} w_\ell,
 \qquad L=2^{k-1}
$$
where $L$ is the **least power of two strictly greater than $W$**. Set $D=L-1-W$. For every unit $u$ modulo $24L$ form the following list of classes modulo $24L$.
$$
            u\,13^a,\qquad -S\,u\,13^a
            \qquad (a\text{ a binary submask of }D).
$$
Here $S\equiv1\bmod3$, $S\equiv-1\bmod8L$. The two entries in each pair agree modulo $8L$ and are opposite modulo three. A submask means any sum of a subset of the powers of two in $D$, including zero.

**Theorem.** An odd number of list entries have the following property. For every prime $q$ in that class not dividing $6M$, the trace $t_k$ in [§2 of the reflection test](paired-support.md#2-why-collisions-do-not-cost-a-trace-equation) is one at $N=Mq$. Therefore with $\eta_i=\zeta_N^i+\zeta_N^{-i}$ and $B_i=(z-\eta_i)/(-1-\eta_i)$, the ratio $B_2/B_1$ is nonsquare in $\mathbb Q(\zeta_N)^+$ for every rational $z$ with $v_2(z+1)=2$.

Three consequences explain the size of this family.

* At least $2^{\operatorname{popcount}(W)-1}/L$ of all unit classes work, where popcount counts the ones in binary. Each class contains infinitely many primes by Dirichlet's theorem. The assertion is about completing $M$. It gives no density claim among all integers.
* If $W=L-1$, **exactly one of the two classes modulo three** works for that trace, for any prescribed odd residue modulo $8L$. Other traces can still work on the second class.
* Fix any power of two $H\ge2$. A single list of $H-1$ classes modulo $24H$ suffices for every $M$ with $W<H$. Use $u=1$, both columns, $0\le a<H/2$, and take $S$ at modulus $24H$. Indeed $L\le H$, reduction preserves the two columns, and $D<L/2$. Discard the class of one, which always gives trace zero by the divisor sum. One may choose a prime in each class larger than all primes in any given **finite** collection of such supports. The successful column and row may depend on the support.

For example $M=5\cdot11\cdot23\cdot41$ has weights $1,1,2,2$, so $W=6$, $L=8$ and $D=1$. Four candidates suffice starting at any $u$. At $u=7$ the list is $7,71,91,155\bmod192$ with fourth traces $0,1,0,0$ respectively.

### Proof

Let $U$ act by multiplication of the argument by 13 and use $S$ also for its action on functions. Write $\delta=1+U$, $\epsilon=1+S$, and use the even coefficient function $b_k$ from [the finite differences](paired-support.md#3-an-unbounded-family-by-finite-differences). The two identities proved there give the following equations.
$$
            \delta^L b_k=1,\qquad \epsilon\delta^{L-1}b_k=1 .
$$
In particular $\epsilon\delta^L b_k=0$. For a unit $v$ write $[v]$ for multiplicative translation. Put
$$
 f=\prod_{\ell\mid M,\ \ell\ \mathrm{prime}}(1+[\ell])\,b_k.
$$
The divisor formula in the same note gives $t_k(Mq)=f(1)+f(q)$.

On even functions each $[\ell]$ is $U^j$ or $SU^j$ with $2^{v_2(j)}=w_\ell$. Indeed sign and $S$ can normalize the argument to one modulo twelve, and the valuation follows from $v_2(13^{2^i}-1)=i+2$ since $w_\ell<L$. Multiplication by $\epsilon$ removes every $S$ factor since $\epsilon S=\epsilon$. The product of the remaining $1+U^j$ starts at degree $W$ in $\delta$ with coefficient one. Hence
$$
                    \epsilon\delta^D f=\epsilon\delta^{L-1}b_k=1.
$$
Expanding $\delta^D=\prod_{2^i\text{ in }D}(1+U^{2^i})$ gives exactly the two columns of the list at $u$, using evenness to replace $S$ by $-S$. The constant $f(1)$ cancels. Thus the entries sum to one modulo two. The list size is $2^{1+\operatorname{popcount}(D)}$ and $\operatorname{popcount}(D)=\log_2L-\operatorname{popcount}(W)$. Average over $u$, using that every multiplier permutes the unit classes, to get the stated fraction.

## 2. Testing a support without factoring a polynomial

Now fix **any** composite squarefree $N$ prime to six, without adding primes. Retain the notation $E_j$ of the reflection test. A nonsymmetric pair $E_{-k}\ne E_{k+1}$ certifies the ratio obstruction since $t_0=0$ and $t_{k+1}+t_k=E_{-k}+E_{k+1}$. For each $d\mid N$, $d>1$, take the following three arithmetic progressions of positive $i<d/2$ with step four. Entries are residues modulo four.

| $d\bmod12$ | $i<d/3$ | $i>d/3$ |
|---:|---:|:---|
|1|1|2, 3|
|5|3|0, 1|
|7|1|3, 0|
|11|3|1, 2|

Let $P_d$ be their union and for any $v$ prime to $d$ set
$$
 F_d(v)=\sum_{i\in P_d}
 \left(\left\lfloor\frac{3vi}d\right\rfloor+
       \left\lfloor\frac{vi}d\right\rfloor\right)\bmod2.
$$
The formula is
$$
 E_{-k}+E_{k+1}=\sum_{1<d\mid N}
                 \big(F_d(2^k)+F_d(2^{-k-1})\big).
$$
Arguments in the two terms can be reduced modulo $d$. Each progression needs two ordinary floor sums, computable by the Euclidean algorithm in $O(\log d)$ arithmetic operations. With the divisors and successive modular powers kept available, a row comparison costs $O(2^{\omega(N)}\log N)$ operations. This removes the polynomial degree from the calculation. It does not bound the number of comparisons needed to prove a row symmetric.

### Why three progressions appear

First sum over all nonidentity $d$-th roots modulo inversion. Grouping by exact order and using Möbius inversion gives the primitive sum at $N$ by summing over all $d\mid N$, since $N$ is squarefree and signs disappear modulo two.

Write $X=z^3$ at a nonidentity $d$-th root $z$ in characteristic two. The digit $A=1/(1+z+z^{-1})$ and its partner $B$ have representatives
$$
 A=\sum_{d/3<i<2d/3} X^i,\qquad
 B=A^2+A^3+A^4=(1+z+z^{-1}+z^2+z^{-2}) A^4 .
$$
The first formula follows by the geometric sum, the second by dividing by $A^4$. Reduce powers modulo $X^d-1$. The coefficient at $X^i$ of $B$ counts pairs $(c,j)$ with $-2\le c\le2$, $d/3<j<2d/3$, $12j\equiv 3i-c\bmod d$. For $0<i<d/2$ write $12j=3i-c+hd$. Then $h$ runs from four through seven below $d/3$ and three through six above $d/3$, subject to divisibility by twelve. Indeed the exact split depends on whether $3i-c$ exceeds $d$, but crossing or meeting that boundary changes only candidates within one of $4d$ or $8d$, none divisible by four except the endpoints themselves. The endpoints are not divisible by three. Counting $3i-c+hd\equiv0\bmod12$ over the five $c$ and four $h$ gives the table.

For $1\le i\le(d-1)/2$ the sum of $X^i+X^{-i}$ over these roots modulo inversion equals one, by the full geometric sum. The sum of the product of two such pairs is one for equal indices and zero for unequal indices. Thus in the sum of $B\,\sigma^j A$, with $\sigma$ doubling the exponents, the part depending on $j$ is just the dot product of the paired coefficients. Constant terms and sums of coefficients are unchanged under doubling and cancel between the two directions. The coefficient of $\sigma^j A$ at $i$ is the indicator that $2^{-j}i\bmod d$ lies between $d/3$ and $2d/3$, exactly the floor parity above. This gives both directions in the formula.

## 3. Computational scope

The [C++ check](reflection_scan.cpp) found asymmetry for **all 4,808,665** eligible composite supports through $20,000,000$. The last first nonzero trace was $t_{27}$ at $9,139,319=7\cdot17\cdot76801$. The early entries use the period $24\cdot 2^k$ of $b_k+b_{k+1}$ from the logarithmic derivative. Set the cache size to zero to use only the floor formula. The [separate audit](audit_reflection_grid.py) checks the count by Möbius inversion, the progression formula against direct polynomial products, and the completion list against the original logarithmic derivative.

These conclusions concern the square ratio. The passage from a missing Lucas witness to that ratio still needs the [arithmetic hypotheses](paired-support.md#1-statement). No general reflection theorem, human review or Lean certification is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and writing.

Run from this directory with a C++17 compiler and Python with NumPy and SymPy.

~~~sh
g++ -O3 -std=c++17 reflection_scan.cpp -o reflection_scan
./reflection_scan
python3 audit_reflection_grid.py
~~~

The audit also rechecks the last example without the floor sums, progression table or period cache, using the five translates of $A^4$ directly.
