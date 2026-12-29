# One set of primes, infinitely many domino widths

**Proof draft for independent review.** Pick a positive integer $j$. Use its prime factors to build any $n>1$, with repetitions allowed and no obligation to use every prime. At width $n-1$, ask whether Stanley's explicit polynomial $Q_{n-1}$ for domino tilings is irreducible over $\mathbb Q$. We use the denominator for all lengths **before cancellation**, as in the [rectangle expansion](../../../dominoes/stanley.md).

For example, $j=15$ gives widths $3^a5^b-1$ for $a,b\ge0$ with $a+b>0$. We will check that **every** one of these widths works. At $j=21$, the single choice $n=7$ is enough to disqualify the whole set.

![For j equal to 15, a table of widths from powers of 3 and 5. For j equal to 21, the order-seven block splits the signs into two groups.](support-domino.svg)

## Result and scope

Write $\operatorname{rad}(n)$ for the product of the distinct primes of $n$. Define
$$
 \mathcal J=\{j\ge1:\ Q_{n-1}\text{ is irreducible over }\mathbb Q
 \text{ for every }n>1\text{ with }\operatorname{rad}(n)\mid j\}.
$$
Our proposed result is that $\mathcal J$ has natural density $D$ among **all positive integers** with
$$
 0<D\le\frac37.
$$
The same set results if we require only $\operatorname{rad}(n)=\operatorname{rad}(j)$ in the test. Even with that restriction the exponents range independently over all positive integers.

**Finite support result.** For odd $n>1$ with $\operatorname{rad}(n)\le10^6$, the proposed argument and the checks in §4 give irreducibility of $Q_{n-1}$ exactly when $7\nmid n$. There is no upper bound on $n$ in this statement. It uses the height bound, the arithmetic in §2 and the finite calculation, independently of the density estimate.

The [single-width density argument](../../../dominoes/stanley-density.md) asks about $Q_{j-1}$ alone. Here a single $j$ can require checking arbitrarily large widths, and even a prime factor of $j$ appearing only once can occur to any power in $n$. The [support tail estimate](all-supports.md) supplies the extra uniformity. The positivity argument uses that estimate and the Galois argument below. It does not assume a classification of Pell squares.

There is a separate criterion for equality. Let $P_0=0$, $P_1=1$, $P_{m+2}=2P_{m+1}+P_m$ and put
$$
 L_m=\prod_{d\mid m} P_{m/d}^{\mu(d)}
     =\Phi_m(1+\sqrt2,1-\sqrt2)\qquad(m>1),
$$
where $\mu$ is the Möbius function and $\Phi_m$ is the homogeneous cyclotomic polynomial. Using the Pell case of the [real return theorem](return-rank.md), proved directly in §2 below, we obtain
$$
 D=\frac37\quad\Longleftrightarrow\quad
 L_m\text{ is nonsquare for every odd }m>1\text{ with }7\nmid m.
$$
In particular, the [proposed Pell classification](../../../dominoes/pell-classification.md), if accepted, gives exactly $\mathcal J=\{j:\gcd(j,14)=1\}$. Only its odd case away from multiples of seven is needed. We do not reprove that classification here.

## 1. How one block can decide a width

Let $n$ be odd. In the [branch description](../../../dominoes/stanley-density.md#1-labels-and-their-projections), the reciprocal roots, counted with multiplicity, correspond to all sign choices in
$$
 \prod_{1\le h<n/2}\frac{A_h+\epsilon_h\sqrt{d_h}}2,
 \qquad A_h=2\cos(\pi h/n),\qquad d_h=4+A_h^2,
 \qquad \epsilon_h\in\{1,-1\}.
$$
Take positive square roots initially. A block of order $m\mid n$, $m>1$, consists of the positions with $h/n$ of reduced denominator $m$. The same block occurs at every multiple of $m$. Pairing inverse primitive $m$th roots $\xi,\xi^{-1}$ gives
$$
 \prod_{h\text{ in the block}} d_h=L_m,\qquad
 \prod_{h\text{ in the block}} A_h^2=\Phi_m(-1,1)=1.
$$
Indeed the first paired factor is $6+\xi+\xi^{-1}$ and the second is $2+\xi+\xi^{-1}$. The last equality follows by evaluating the factorization of $X^m-1$ at $-1$ successively for odd divisors. All $A_h$ are positive, so their product in the block is one.

Automorphisms permute positions in each block, sending $A_h$ to $s_h A_{h'}$ and $\sqrt{d_h}$ to $t_h\sqrt{d_{h'}}$ for signs $s_h,t_h$. The label at the new position is $s_ht_h\epsilon_h$. The product of the $s_h$ in each block is one. If $L_m$ is square, the product of the $t_h$ there is also one. The product of the block labels is then invariant, so the action cannot be transitive.

Transitivity on labels is equivalent to irreducibility. The all-positive product has strictly greater absolute value than every other one, so its value occurs just once. A transitive action therefore gives distinct values in a single orbit. Conversely, irreducibility in characteristic zero requires distinct roots in one orbit.

**Adding a block.** A Pell witness at $m$ is a prime $\ell\nmid8$ occurring for the first time at $P_m$ and to odd order. The reduced root ratio has order $m$ at $\ell$, so $\ell\nmid m$, $m\mid\ell\pm1$ and the valuation in $L_m$ equals that in $P_m$. Since $m$ is odd, $\ell\ge 2m-1$. If every block has a witness, add the blocks in increasing order of $m$. The [block argument](../../../dominoes/stanley-density.md#2-adding-a-block) gives transitivity at each step.

In detail, the field generated by the cyclotomic fields for the blocks so far is unramified at the new witness $\ell$, since every order so far is smaller than $\ell$. At a prime above $\ell$ exactly one of the new $d_h$ vanishes on reduction, by the norm identity and the fact that two roots of unity with equal trace coincide up to inversion after reduction. Reduction preserves every order present. Thus that valuation is odd and every earlier $d_h$ is a unit there. Adjoining the earlier square roots is unramified there as $\ell$ is odd. Conjugating isolates each new position in turn. Every nonempty product of new radicands therefore has an odd valuation somewhere over the enlarged field. Independent flips of all new signs are possible while fixing the earlier ones. Earlier automorphisms extend, proving the step.

## 2. From a missing witness to an invariant

For odd $m>1$, a Pell witness exists at $m$ if and only if $L_m$ is nonsquare. A witness excludes a square by its valuation. In the converse direction, every prime of $L_m$ is odd since $P_m$ is odd. A prime outside $m$ dividing $L_m$ first appears at $m$ with the same valuation, by [cyclotomic reduction](return-rank.md#1-locate-the-old-factor).

**An elementary argument for the returning prime.** Suppose $q\mid\gcd(m,L_m)$ is prime. The order $H=m/q^{v_q(m)}$ of the root ratio modulo $q$ divides $q\pm1$, since Frobenius fixes or exchanges the roots. Order one would force $q\mid8$, so $H\ge3$ is odd. Thus $H\le(q+1)/2<q$, making $q$ the largest prime of $m$ and the only possible index prime in $L_m$.

Write $m=Hq^e$, $h=m/q$, $a=1+\sqrt2$, $b=1-\sqrt2$, and
$$
 T_v(d)=P_{dv}/P_d.
$$
At a prime over $q$, the two units $a^h,b^h$ reduce to the same $u\in\mathbb F_q^\times$, fixed by Frobenius. In particular $T_v(h)\equiv v u^{v-1}\bmod q$. Moreover $T_q(h)$ has valuation exactly one. Indeed put $c=a^h-b^h$ and expand $((b^h+c)^q-b^{hq})/c$. All terms beyond $q b^{h(q-1)}$ vanish modulo the square of the prime ideal, since $q$ is odd, and $q$ is unramified. As $L_m\mid T_q(h)$, we have $v_q(L_m)=1$.

For any odd positive $d$, $T_v(d)$ is term $v$ of the sequence
$$
 V_0=0,\quad V_1=1,\qquad V_{i+2}=B V_{i+1}+V_i,
 \qquad B=a^d+b^d\text{ positive and even}.
$$
In this argument $(u/v)$ denotes a Jacobi symbol. For coprime positive odd $v,w$ we claim $(V_v/V_w)=1$. This special case of [Granville, Corollary 6.4](https://arxiv.org/abs/1212.6306) has a short proof. Every odd-indexed term is $1\bmod4$, since even-indexed terms are even. For
$$
 A=\begin{pmatrix}B&1\\1&0\end{pmatrix}
$$
we have $A^w=V_w A+V_{w-1}I$. Taking determinants modulo $V_w$ gives $A^{2w}\equiv-I$. The upper right entry of $A^k$ is $V_k$, with $V_{-k}=V_k$ for odd $k$ by matrix inversion. Thus reducing $v$ to the absolute value of its least residue modulo $2w$ changes $V_v$ by at most a sign modulo $V_w$. Neither that sign nor swapping the two terms by quadratic reciprocity changes the symbol. Starting with the larger index on top, the new index is strictly smaller than $w$ unless $w=1$. Repeating ends at the symbol with denominator one, proving the claim.

Choose a positive odd $r$ that is a quadratic nonresidue modulo $q$. Then $(T_r(h)/q)=-1$. On the other hand
$$
 L_m=\prod_{f\mid H}T_q(h/f)^{\mu(f)},\qquad
 T_r(h)T_f(h/f)=T_{fr}(h/f).
$$
The first equality follows by grouping the divisors with and without $q$ in Möbius inversion. For every $f\mid H$, the Jacobi symbols of both $T_f(h/f)$ and $T_{fr}(h/f)$ modulo $T_q(h/f)$ equal one, by the claim and $q\nmid fr$. Hence the symbol of $T_r(h)$ modulo each of those denominators is one. By multiplicativity (clearing negative powers first), $(T_r(h)/L_m)=1$. If $m$ had no witness, then $L_m=q y^2$, forcing this last symbol to be $-1$. This contradiction settles the return case and proves the claim about ordinary squares.

For example, $P_3=5$ and $L_{15}=1345=5\cdot269$. The old prime 5 has returned at 15. Taking $r=3$ gives $T_3(3)=P_9/P_3=197$. Its symbols at 5 and 269 are both $-1$, giving $+1$ at their product. The prime 269 supplies the witness at 15.

It follows that, for odd $n>1$, $Q_{n-1}$ is irreducible exactly when no $m>1$ dividing $n$ has square $L_m$. For $\mathcal J$ we must consider **all** such $m$ supported on the primes of $j$.

For even $j$, the choice $n=2$ gives $Q_1(z)=1-z^2$. Even when every prime of $j$ must occur, take $n=2\operatorname{rad}(j)^2$. In the even-$n$ expansion there is an extra overall sign. It transforms by the character of $\sqrt{n/2}$, which is rational here, so the two choices cannot belong to the same orbit. For odd $j$, if a bad block $m$ uses only some primes of $j$, multiply $m$ by the missing primes to obtain an $n$ of full support still containing this block. This proves the assertion about the two tests for $\mathcal J$.

## 3. The density and a finite test for each cutoff

The divisors to avoid are
$$
 \mathcal B=\{2\}\ \cup\ \{\operatorname{rad}(m): m>1\text{ odd},\ L_m\text{ square}\}.
$$
By §§1–2, membership in $\mathcal J$ is exactly avoidance of this list. In particular $2$ itself is a bad support since $P_2=2$ and its only prime divides the discriminant. More generally one could first avoid all bad Pell supports above one to obtain a sufficient condition using §1 alone.

Let $D_T$ denote the density when avoiding only divisors in $\mathcal B$ up to $T$. This is a periodic condition. By the [all-supports estimate](all-supports.md), the proportion of integers through any $N$ missed by truncation is $O((\log T)^{-1/1000})$. Hence the full density exists and
$$
 0\le D_T-D\ll (\log T)^{-1/1000}.
$$
For positivity, fix a cutoff with tail probability at most $1/2$. The initial avoidance event has positive density, since residue one modulo the common period works. In a complete residue system modulo a product of distinct primes, the divisibility indicators are independent. Avoiding the initial list and avoiding any finite further list are both decreasing events in those indicators, hence positively correlated by the one-coordinate covariance inequality and induction. Their joint density is at least half the initial density. Pass to the limit. This argument also works with the sufficient condition alone.

Since $L_7=P_7=13^2$, we must avoid both 2 and 7, giving $D\le 3/7$. Any square at an odd $m>1$ coprime to seven would by itself exclude a further proportion $3/(7\operatorname{rad}(m))$ by the Chinese remainder theorem. Conversely, if there is no such square then avoiding 2 and 7 suffices. This proves the equality criterion.

**Making $D_T$ finite.** Fix odd squarefree $R>1$ and write $m=Rt$ with $\operatorname{rad}(m)=R$. Set $a=1+\sqrt2$, $b=1-\sqrt2$. Then
$$
 L_m=a^{t\varphi(R)}\Phi_R((b/a)^t,1).
$$
This uses reciprocity and the identity $\Phi_m(X,1)=\Phi_R(X^t,1)$ since every prime of $t$ divides $R$. The prefactor is square in $\mathbb Q(\sqrt2)$. The input $(b/a)^t$ is a unit small at just one real place. Its height in bits is $t\log_2 a$ and its relative gap to half is $1/2$. The [square-value bound](height-gap.md) therefore implies that a square requires
$$
 t\log_2 a\le12\varphi(R),\qquad t<10\varphi(R).
$$
For the last inequality, $a^5=41+29\sqrt2>64$. Thus only finitely many lifts of each $R\le T$ need testing. The asymptotic tail bound gives no practical error bar on $D$ at the cutoffs below.

## 4. Examples and checks

Here are all the lifts left by the rounded bound $t<10\varphi(R)$ for $j=15$. In the table $t=m/R$.

| $R$ | Possible $t$ | Square $L_{Rt}$ |
|---|---|---|
| 3 | 1, 3, 9 | None |
| 5 | 1, 5, 25 | None |
| 15 | 1, 3, 5, 9, 15, 25, 27, 45, 75 | None |

Run `python3 -B audit_support_domino.py` with Python 3.10 or later, SymPy and assertions enabled. The [audit](audit_support_domino.py) checks 191 candidate indices for all 40 odd squarefree supports from 3 to 100. The only excluded divisors through 100 are 2 and 7, so the proposed bound gives $D_{100}=3/7$.

**Larger support check.** For odd squarefree $R$ and each allowed $t$, seek an odd prime $\ell$ with
$$
 \prod_{d\mid R}\left(\frac{P_{td}}{\ell}\right)=-1.
$$
Here the factors are Legendre symbols. A negative product certifies that $L_{Rt}$ is nonsquare. Indeed all terms are units at $\ell$, and inversion does not change a nonzero symbol in the Möbius formula. The calculation tabulates the Pell recurrence modulo each odd prime below 1,000 and checks that the recorded period returns to $(0,1)$. The generator for $t$ tries each power of one prime at a time, applying the reduced size bound recursively to the remaining primes.

The default run reaches $R\le100{,}000$. It checks 40,526 odd squarefree supports above one and 870,571 lifts. Only $m=7$ lacks a certificate and the recurrence gives $L_7=169$ directly. The largest certificate prime is 257.

The longer run, `python3 -B audit_support_domino.py --million`, checks **405,285** odd squarefree supports above one through $10^6$, comprising **13,158,661** candidate indices. The largest index tested is 9,785,946,075,901 and the largest certificate prime is 263. Again only 7 remains. Thus $D_{10^6}=3/7$. Every divisor of an odd $n$ with $\operatorname{rad}(n)\le10^6$ has radical at most $10^6$, proving the stated finite support result. The [recorded outputs](audit_support_domino.txt) cover both runs. The earlier [finite classification](../../../dominoes/sign-classification.md) uses a cutoff on $n$ itself and also handles even $n$ in its range.

For a sample certificate at the largest index, $m=317\cdot3137^3$, take $R=317\cdot3137$, $t=3137^2$ and $\ell=31$. The four subscripts $td$ for $d=1,317,3137,R$ reduce modulo the period 30 to $19,23,23,1$. Their Pell residues are $6,14,14,1$. The product is a nonresidue since 6 is a nonresidue modulo 31.

Separately the script compares two integer evaluations of $L_m$ for 2,500 odd indices from 3 to 5,001. It finds 14 returns and one square, at 7. At each return it also compares the two Jacobi symbols in §2. It checks the paired products by the recurrence $T_0=2$, $T_1=x$, $T_{i+2}=xT_{i+1}-T_i$ at $x=-2,-6$. For odd $m$, the roots of $T_m(x)-2$ are 2 once and the nontrivial inverse-pair traces twice, which gives the product checks at those two inputs.

Finally the script counts domino tilings directly by filling columns. At widths 1, 2, 4, 6, 8, 10 and 12 it uses the first $2M$ counts, including the empty rectangle, to solve for the degree-$M$ denominator with constant term one, where $M=2^{\lceil k/2\rceil}$ at width $k$. The rectangle expansion guarantees a solution, and the square system is invertible in these tests. Factoring over $\mathbb Q$ gives degrees $1,1$ at width 1 and $1,1,3,3$ at width 6. All five other polynomials are irreducible. The two sign groups at width 6 can each split further.

These finite checks do not certify the Galois, height, return or density arguments. Ian Doxsee used Astra 6.3 extensively for the research, computations and writing. ChatGPT and Codex assisted with the mathematics, checks and exposition. No priority claim is made.
