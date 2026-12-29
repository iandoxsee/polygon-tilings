# Testing an old prime at its own powers

**Proof draft for independent review.** For coprime nonzero $P,Q$ with $Q\equiv2\pmod4$ and $P^2<4Q$, write $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime away from the discriminant that divides $U_n$ to odd order and divides no earlier positive-index term.

**Theorem with a finite check.** Let $N$ have at least two distinct odd prime factors, and suppose every prime of $N$ occurs at least twice. Let $q$ be its largest prime, $e=v_q(N)$ and $h=N/q^e$. There is a witness at $N$, and also at $2N$ for odd $N$, if **any** of the following holds.

* $h$ divides neither $q-1$ nor $q+1$.
* $q\le100000$.
* The signs at $q$ pass the test in §3, or the signs at **one** power $q^j$, $2\le j\le e$, pass the test in §4.

The exponents can be arbitrarily large. The first case is the [four-slope theorem](crossings.md). This draft treats the remaining possibility $h\mid q\pm1$. It gives two criteria without a size bound, and two independent computations for the second case. We do not prove that the criteria always succeed.

**Idea.** The prime $q$ can return from an earlier term. In the upper sign comparison it then contributes a complicated extra bit. Test in the smaller field of conductor $q^j$ instead. There the extra bit is just the Legendre symbol of the multiplier, and it agrees with the sign over a full list of embeddings. The actual signs come from a cutoff, so they repeat on short intervals. This conflict can be detected even when the available units do not realize every sign pattern.

![Two arrays of positions for the prime 197. In one array the sign comparisons require three odd row sums, although every column sums to zero modulo two.](windows.svg)

## 1. What a missing witness would imply

Assume $h\mid q\pm1$. Write $a=\operatorname{rad}(h)$ for the product of its distinct primes. Put $c=\gcd(a,2)$ and $A=a/c$. Then $A$ is odd, $A\ge3$, and $a^2\mid h$, so $q\ge a^2-1$.

We use [the arithmetic comparison](comparison.md), with the [order argument for arbitrary support](compression.md#arithmetic-inputs). Under failure, only a prime over $q$ can contribute odd valuation to the Lucas factor in the real cyclotomic field of conductor $N$. Its residue degree is one and there is at most one such prime. If its valuation is even or the prime is absent, the [four-slope proof](crossings.md#1-the-two-sign-equations-we-need) already gives a contradiction. Indeed that proof needs only zero contribution. Thus assume odd valuation.

Take $m=q^j$, $1\le j\le e$. Test the real unit
$$
 E_r(z)=z^{(1-r)/2}(1-z^r)/(1-z),\qquad z=\zeta_m^x,
$$
where $x$ is a unit modulo $m$ and $r$ is positive, odd and prime to $q$. All these units can be tested in the top field.

* The reference has trivial bit. Its relative norm is totally positive and 1 modulo four. The trace of $\zeta_N+\zeta_N^{-1}$ vanishes already on removing a repeated prime of $h$, still above $m$. This is the [repeated-prime argument](descent.md#2-what-removing-a-prime-does).
* At the old prime $z$ reduces to 1, so the geometric series reduces to $r$. The local bit is $\lambda_q(r)$, zero on squares modulo $q$ and one on nonsquares.
* The real bit is a sum on $1\le t\le k$ with $(t,N)=1$ for a common cutoff $0\le k<N/2$. For the suffix at $2N$ the full sign of this lower unit is repeated $q^{e-j}\varphi(h)$ times, an even number. It therefore gives the same prefix equation.

The sign bit at a unit $y\bmod m$ is
$$
 S_r(y)=\lfloor ry/m\rfloor+\lfloor y/m\rfloor\pmod2.
$$
It is periodic and invariant under negation. On $G_m=(\mathbb Z/m)^\times/\{\pm1\}$ set
$$
 B_m(y)=\#\{1\le t\le k:(t,a)=1,\ t\equiv\pm y\pmod m\}\pmod2.
$$
Thus for every $x,r$ as above,
$$
 \sum_{y\in G_m} B_m(y) S_r(xy)=\lambda_q(r). \tag{1}
$$

The all-ones vector also satisfies (1). Indeed the full sign is the permutation sign of multiplication by $r$ on the units modulo $m$. To see this, pair opposite units, using odd lifts modulo $2m$ and the function $[y\bmod 2m>m]$ to choose sides. The sine bit records a change of side. Permuting whole pairs gives even sign. The unit group is cyclic of even order, so multiplication by a generator has odd sign and the kernel is its squares, exactly the squares upon reduction modulo $q$.

In particular $B_m$ cannot be zero. More precisely, $B_m+\mathbf1$ is orthogonal over $\mathbb F_2$ to the space $C_m$ spanned by the translates of $S_r$ for one fixed odd primitive root $r$ modulo $m$. This space is stable under translations.

**The two earlier examples.** Already at $m=q$, $r=5$, $x=1$ the [two inputs that defeated the short upper tests](crossings.md#6-why-the-old-prime-exception-matters) give, respectively, real and local bits $(0,1)$ for $q=37$ and $(1,0)$ for $q=241$. Neither passes (1).

## 2. A cutoff has few changes of formula

Use representatives $0<y<m$ prime to $m$. Write $k=Lm+b$, $0\le b<m$, and $u(t)=[(t,a)=1]$. Directly from the positive and negative lifts,
$$
 B_m(y)=\sum_{v=0}^{L-1+[y\le b]}u(vm+y)
       +\sum_{v=1}^{L+[y\ge m-b]}u(vm-y). \tag{2}
$$
An empty sum is zero. The two endpoints change at most twice across the whole range. In the lower half there is at most one break, after $b_* = \min(b,m-1-b)$.

On any interval of fixed endpoints, (2) is periodic in $y$ with period $a$. We also need the following stronger fact. On a progression of $A$ positions in such an interval, of step $c i$ with $A\nmid i$, the sum of $B_m$ is even. For each summand of (2) the parity requirement when $a$ is even is constant. Modulo the odd part $A$, let $d=(i,A)$. The primes of $d$ either always allow the term or always exclude it. At the remaining primes the progression runs through every residue modulo $A/d$ exactly $d$ times. Thus the number of surviving positions is either $d\varphi(A/d)$ or zero. It is even because $A/d>1$ is odd.

## 3. Two short intervals at the prime

Here $m=q$. Suppose an odd-sized set $I$ of positive odd integers satisfies
$$
 4ai<q,\qquad A\nmid i\quad(i\in I),\qquad \mathbf1_I\in C_q. \tag{3}
$$
The last expression is the indicator of those positions in $G_q$. By translation and (1),
$$
 \sum_{i\in I} B_q(ix)=1\quad(x\in G_q).
$$
Use either $x=1+cj$ or $x=(q-1)/2-cj$ for $0\le j<A$. For the first choice, every $ix$ lies below $q/4$. For the second, the representatives are
$$
 (q-i)/2-icj,
$$
strictly between $q/4$ and $q/2$ since $i$ is odd and $i(cj+1)\le ia$. If $4b_*\ge q$ take the first choice. Otherwise take the second. All entries are on one side of the break. Summing by rows gives $A$ ones. Summing by columns gives zero by §2, a contradiction.

**How to check membership.** Put $n=\varphi(m)/2$. Enumerate $G_m$ by $1,r,\ldots,r^{n-1}$ for the primitive root used in §1. Use the binary polynomial
$$
 J_m(Z)=\sum_{j=0}^{n-1} S_r(r^j) Z^j.
$$
Its cyclic shifts span the ideal generated by $J_m$ modulo $Z^n-1$. Thus an indicator belongs to $C_m$ exactly when its polynomial is divisible by $\gcd(J_m,Z^n-1)$. This works for even $n$ as well. For $m=q$, reduce each allowed monomial modulo this gcd and ask by binary elimination whether an odd sum gives zero. In the full-rank case $I=\{1\}$ works since $q>4a$ for the eligible primes. Indeed for $a\ge5$ use $q\ge a^2-1$ and for $a=3$ the smallest eligible prime is 17.

For the figure, $q=197$, $a=3$, $r=199$. The gcd is $Z^3+Z+1$. The logarithms of $5,7,11$ up to sign are $89,48,29$. The three monomials have remainders $Z^2+Z+1,Z^2+1,Z$, which sum to zero. This explains why a deficiency of three still allows a contradiction.

## 4. What would have to go wrong at every higher power

Let $m=q^j$ for $2\le j\le e$, $M=m/q$ and $n=\varphi(m)/2$. Define the deficiency on the new part by
$$
 D_j=\deg\gcd_{\mathbb F_2[Z]}\left(J_m(Z),\frac{Z^n-1}{Z^{n/q}-1}\right).
$$
**Criterion.** A witness follows if any one of these levels satisfies
$$
 D_j\le \lceil q/3\rceil-a. \tag{4}
$$
In particular equality of the signature deficiencies at $q$ and $q^2$ suffices, even if the prime level has deficient rank.

Here are the space and dimension details. Let $V$ be the space of binary vectors on $G_m$. Let $\tau$ generate the order-$q$ group of translations fixing the lower level $M$. Write $W=(1+\tau)V$. This consists of the vectors of sum zero on each fiber. Its orthogonal complement consists of the constant vectors on each fiber. These two spaces are complementary since $q$ is odd. In the cyclic polynomial model $W$ is the ideal generated by $Z^{n/q}-1$. The other factor of $Z^n-1$ is coprime to this one, as it reduces to $q=1$ modulo the first. Thus $W\cap C_m^\perp$ has dimension $D_j$ by the Chinese remainder theorem and orthogonality. Equivalently, projecting $C_m$ to $W$ leaves codimension $D_j$ there. Projecting to the lower level uses the sum of signs over the lifts. This is the lower sign because the norm of $E_r(\zeta_m)$ is $E_r(\zeta_M)$, by multiplying over the $q$ lifts. Hence $D_j$ is also the increase in deficiency. The chosen generator stays primitive downstairs. Changing generators does not change the sign span, since $E_{uv}(z)=E_u(z)E_v(z^u)$ and an odd primitive root generates every odd unit modulo $2m$.

Suppose failure holds. Choose a fiber on which $B_m$ is nonzero. Its representatives can be taken as $y+tM$, $0\le t<q$, for a fixed unit $0<y<M$. In that order the fiber has an interval of at least $\lceil q/3\rceil$ positions on which neither endpoint in (2) changes. This length is at least $a$ since $q\ge a^2-1$ and $a\ge3$. On the interval the values repeat at distance $a$. The fiber cannot be constant one, because $A$ values taken at stride $c$ there sum to zero by §2 with $i=M$, whereas $A$ is odd.

Multiplication by $1+M$ shifts the fiber index by $y\bmod q$ since $m\mid M^2$. Thus we can choose a generator $\tau$ acting by a single step on this fiber. The vector
$$
 v=(1+\tau^a)B_m
$$
lies in $W\cap C_m^\perp$ by (1), as the difference kills the constant vector. It is nonzero on our fiber since $q\nmid a$ and the fiber is nonconstant. Its entries include at least $\lceil q/3\rceil-a$ consecutive zeros. Follow that run cyclically up to the next one. A run of $d$ zeros followed by a one gives $d+1$ independent shifts of $v$. Indeed at the positions of this run and the final one the shifts by $0,\ldots,d$ steps give a triangular matrix after reversing row order. This contradicts (4).

The [earlier layer criterion](../interval/layer.md) for a different coefficient family uses the same sign polynomial and requires zero deficiency on the new part. Here the interval argument allows a positive deficiency. For context on observed stability see [Dummit, Dummit and Kisilevsky, Remark 4](https://arxiv.org/abs/1809.02185). No uniform bound on $D_j$ is assumed as a known result.

## 5. Independent checks and remaining question

[The prime test](prime_window.py) enumerates all $q\le100000$ and squarefree $a>2$ with $a^2\mid q-1$ or $a^2\mid q+1$. Among 8,273 pairs, 7,116 passed with full rank and 1,149 more by (3). For the eight others the code checks (1) directly with $x=1$ over one period of length $aq$ in $k$. The summand is periodic in the position and its sum over one period is zero by reflection. [Output](prime_window.txt).

[An independent C++ check](verify_windows.cpp) uses a different enumeration and no sign-space computation. It checks all 4,155,823,252 cutoff residues directly against the Legendre bit. Each bit of a word is an exact sign. The 72 cutoffs agreeing on the first 64 sampled multipliers all fail on further multipliers. [Output](verify_windows.txt). [A separate audit](audit_windows.py) builds sign matrices directly, checks the example at 197 and verifies the lower bound on the number of independent shifts on 52,210 nonzero updated fibers. See [audit output](audit_windows.txt).

[Lean](Windows.lean) checks the locations, the parity contradiction assuming the column sums and translated sign law, and the triangular independence argument. [Axioms](windows-lean.txt). The number theory, translation to binary sign spaces and finite computations are outside Lean.

~~~sh
python3 -B prime_window.py 100000 | diff - prime_window.txt  # requires SymPy
g++ -O3 -std=c++17 -Wall -Wextra verify_windows.cpp -o /tmp/verify-windows
/tmp/verify-windows | diff - verify_windows.txt
python3 -B audit_windows.py | diff - audit_windows.txt  # requires SymPy
cd ../../lean
lake env lean ../lucas-frontier/sieve/Windows.lean | diff - ../lucas-frontier/sieve/windows-lean.txt
~~~

A missing witness would require both failure of (3) and $D_j>\lceil q/3\rceil-a$ for **every** higher layer through $e$. Since $a\le\sqrt{q+1}$, for $q>100000$ this would require more than 33,000 missing dimensions already on the new part at $q^2$. We have not excluded that conjunction for all primes. Indices with primes occurring once are also outside this theorem. This research draft concerns [Granville, §7](https://arxiv.org/abs/1212.6306). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, writing and verification. Independent review is pending.
