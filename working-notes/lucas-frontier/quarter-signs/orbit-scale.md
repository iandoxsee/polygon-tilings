# A rank-free obstruction from one set of conjugates

[Lean estimates](OrbitScale.lean) · [Arithmetic checks](audit-orbit-scale.py) · [Output](audit-orbit-scale.txt) · [Dyadic lift](dyadic-lift.md) · [Subfield norms](projected-collapse.md)

**Paper proof for review.** Work in the full cyclotomic field so the correction becomes a square. An odd number of conjugates can then be used directly. A simultaneous approximation puts an entire multiplicative coset into a short interval of exponents. These two steps allow a single subfield norm to replace an upper bound on the rank of the entire class group.

## 1. An unbounded family in both directions

Take admissible Lucas coefficients, a prime $p\ge17$, $d=(p-1)/2$ and $h$ the odd part of $d$. In $G=(\mathbb Z/p)^*/\{\pm1\}$ take any coset of the subgroup of order $h$. Write $I$ for its representatives in $[1,d]$, and $A=\max I$.

Suppose $p-1>8hA$. Write $Q=2^c u$ with $u$ odd, $|u|\le 2^r$ and $r\ge0$ an integer. If
$$
                     P^2\le|Q|,\qquad c\ge h(r+7)+3,
$$
then **every $2^a p^b$ with $a\ge0$, $b\ge1$ has an odd-multiplicity primitive witness**. This covers both corrections. No separate class rank or auxiliary prime is assumed.

For example at $p=12289$, $I=\{63,65,128\}$. All admissible $P$ with $P^2\le |Q|$ work when $Q=\pm2^c$ and $c\ge24$, including arbitrarily large coefficients of both discriminant signs. The same applies at $786433$ and $3221225473$. In fact every prime $p=3\cdot4^j+1$ with $j\ge6$ works with $h=3$. Set $z=2^j$, so $I=\{z-1,z+1,2z\}$ is a coset. Indeed $(z-1)^2+(z-1)(z+1)+(z+1)^2=p$, so the ratio of the first two entries has order three, with their negative sum giving the third representative. Also $3z^2>48z$. No infinitude assertion about these primes is needed.

The theorem also works for smaller odd subgroups whenever their subfield norms are known squares as below. At $p=1021$ take $h=3$, $I=\{11,25,36\}$ by the [projected calculation](projected-collapse.md#4-three-deficient-fields), even though the odd part of $d$ is 255. The bound $8hA=864$ suffices.

## 2. Passing to the full field

Set $K=\mathbb Q(\zeta_p)^+$ and $F=\mathbb Q(\zeta_p)$. For $p,2p$ respectively take $s=1,-1$ and use $B_i,R_i,F_i=B_iR_i$ from the [dyadic argument](dyadic-lift.md#2-from-failure-to-one-integral-square), evaluated at $\zeta_p$. In particular $B_i=P^2-Q(2+s\eta_i)$ with $\eta_i=\zeta_p^i+\zeta_p^{-i}$. For this section $Q\not\equiv2\bmod4$ suffices.

At failure write $U_i^*=B_i/(\delta\lambda_i(-\pi_i)^e)$ in the [projected normalization](projected-collapse.md#1-a-test-requiring-no-signature-computation), where $\pi_i=2-\eta_i$. There $e=0,1$ represents the possible prime correction. In $F$ the classes of $F_i$ and $U_i^*$ coincide. Indeed with $v=\zeta_p^{i/2}$, halving modulo $p$,
$$
              -\pi_i=(v-v^{-1})^2,\qquad 2+\eta_i=(v+v^{-1})^2 .
$$
For $4\mid Q$ we have $\delta\lambda_iR_i=1$. For even $P$ it is $s(2+s\eta_i)$, a square by the two identities. For odd $PQ$ it is $\lambda_i^2$. Thus the comparison includes a prime correction even with an odd number of factors.

For every coset in §1, $\prod_{i\in I} U_i^*$ is a square in $K$ by the norm argument to the subfield of 2-power degree. More generally, we may use any nonempty support of a multiple of the [exact-order annihilator](projected-collapse.md#3-from-the-annihilator-to-a-finite-test), or any support with this square-product property. All common multiplicative translates in $G$ inherit it by Galois conjugation. We therefore have
$$
                     y^2=\prod_{i\in I}F_i,\qquad y\in\mathbb Z[\zeta_p].
$$
The square root may be imaginary. The [forced branch proof](dyadic-lift.md#3-the-forced-branch) still applies: two is unramified and $\sigma_2$ is the Frobenius at **every** place over two in $F$. All coefficient bounds and the final polynomial identity there already use the full field. In particular, for $h=|I|$, $S=\sum_{i\in I}i$, the inequality
$$
 p-1>300MSL,\quad L=4096 h\lceil\log_2(2h)\rceil,\quad
 M=\max\{L^2/32,\ \lceil 4\log_2(2(4P^2+16|Q|)^h)\rceil\}        \tag{1}
$$
suffices for witnesses at both indices. We use the weaker of the two dyadic estimates to cover all $Q\not\equiv2\bmod4$ uniformly. For $h=1$ the denominator argument still holds since $57\log_2(4096)/4096<1/4$.

## 3. When the valuation at two is large

Take $c=v_2(Q)\ge3$. Then $P$ is odd, $F_i=B_i$. Write
$$
 H_0=P^2+4|Q|,\quad m=\lfloor\log_2(2H_0^h)\rfloor,\quad
 D=\left\lfloor\frac{m-1}{c-2}\right\rfloor.
$$
A sharper sufficient condition is
$$
                            p-1>8AD.                                \tag{2}
$$

Indeed $y/P^h$ has square one modulo eight. At each dyadic place it is therefore congruent to $1$ or $-1$ modulo four. To see this, first reduce modulo two to get one, then substitute $1+2w$ and use $\bar w^2=\bar w$ in the residue field. Frobenius preserves each place and its choice of sign, so $Y=y\sigma_2(y)$ satisfies $Y/P^{2h}\equiv1\bmod4$ at every such place.

Put $C_i(Z)=2+s(Z^i+Z^{-i})$. The product
$$
 \prod_{i\in I}\sqrt{1-(Q/P^2)C_i(Z)}\sqrt{1-(Q/P^2)C_{2i}(Z)}
$$
using the constant-one binomial series evaluates to $Y/P^{2h}$. Its square is right and the branch is one modulo four. Indeed a term of positive total degree $j$ in $Q/P^2$ has valuation at least $(c-2)j+1$ by $4^a\binom{1/2}{a}\in 2\mathbb Z$ for $a>0$. Hence terms of degree greater than $D$ vanish modulo $2^{m+1}$.

After multiplying by $P^{2h}$ this represents $Y$ modulo $2^{m+1}$ by an integral Laurent polynomial of radius $J=2AD$. Denominators prime to two can simply be inverted modulo $2^{m+1}$. Since $H_0\ge2^{c+2}$ we have $D\ge h$. The polynomial $W=\prod_i B_i(Z)B_i(Z^2)$ has radius at most $3hA\le2J$. The house of $Y$ is at most $H_0^h$. In the power basis of $F$, coefficients of $\zeta_p^JY$ have absolute value at most $2H_0^h<2^{m+1}$ by Fourier inversion. Consequently all coefficients beyond degree $2J$ vanish exactly. As $4J<p-1$, squaring this polynomial gives $Z^{2J}W$ identically. This contradicts the [simple zero](dyadic-lift.md#5-an-exact-polynomial-square-is-impossible) at the largest doubled exponent. This proves (2).

**All powers.** For $2^a p^b$ use stride $w=2^{\max(a-1,0)}p^{b-1}$ and base $p$ or $2p$. With $P^2\le|Q|$ the original roots have modulus at most $2\sqrt{|Q|}$ by the quadratic formula. Thus the sampled trace $P'$ and $Q'=Q^w$ give
$$
 \log_2((P')^2+4|Q'|)\le3+w(c+r+2).
$$
By [strideBudget](OrbitScale.lean), $c\ge h(r+7)+3$ implies
$$
 h(3+w(c+r+2))<(h+1)(cw-2).
$$
Therefore $D\le h$ at every sampled pair, proving §1 by (2) and [shared-support descent](PowerDescent.lean). The support used at each base is the same set of representatives.

**A second range.** If $p-1>64hA$, the same conclusion holds already for **every** $c\ge3$ with $|u|\le2^{c-3}$ and $P^2\le|Q|$. Indeed now
$$
 D\le h\frac{3+w(2c-1)}{cw-2}\le8h
$$
since $w(6c+1)\ge19$. This includes all $Q=\pm2^c$ with $c\ge3$ for each prime $p=3\cdot4^j+1$ with $j\ge8$, by $3\cdot2^{2j}>384\cdot2^j$. In particular it applies at $786433$ and $3221225473$.

## 4. Shortening supports by changing the embedding

Take any available support with $h$ indices represented up to sign by residues $x_i$ modulo $p$. Suppose they are integer linear combinations modulo $p$ of $m$ residues $v_j$, with sum of absolute coefficients at most $C$ for each combination. The trivial choice is $m=h,C=1$. Put
$$
                 D_0=\lfloor(p-1)^{1/m}\rfloor.
$$
A common multiplicative translate has $A<Cp/D_0$. Indeed sort $p$ choices $a=0,\ldots,p-1$ by the $m$ bins $\lfloor D_0(av_j\bmod p)/p\rfloor$. Since $D_0^m<p$, two choices share a box. Their nonzero difference scales each $v_j$ to an integer of absolute value below $p/D_0$ modulo $p$. Apply the triangle inequality and take least absolute representatives. [scale](OrbitScale.lean) checks the box step.

For an odd subgroup of order $h$, choose its order-$h$ lift to the cyclic group modulo $p$, with generator $g$. Take $m=\varphi(h)$, $v_j=g^j$ for $0\le j<m$. The remainders of $X^i$ modulo $\Phi_h(X)$ for $0\le i<h$ give the linear combinations since $\Phi_h(g)=0\bmod p$. Their coefficient sums are at most $C=2^{h^2}$: the coefficients of $\Phi_h$ have sum of absolute values at most $2^m$ by its roots, and each multiply-and-reduce operation costs at most $2^m$. This also works at $h=1$.

For fixed $h$ this reduction and (1) allow $\log(P^2+4|Q|)$ up to a sufficiently small positive constant depending on $h$ times $p^{1/m}$ at large $p$. In particular the improvement from $m=h$ to $m=\varphi(h)$ uses no rank estimate.

## 5. Inside the explicit exception window

Let $B=b^{10000}$ as in [the effective theorem](effective-granville.md). Set $z=\log p$. Suppose the support above has $h\le z^{1/4}$, $1\le m\le h$, $C\le2^{h^2}$, and
$$
                 z\ge \frac{1000 B}{0.999999+0.99/m}.              \tag{3}
$$
Then both indices have witnesses for **all admissible coefficients with $Q\not\equiv2\bmod4$**. In particular this is independent of any class rank when $h$ is the odd part of $d$ and $m=\varphi(h)$.

For a failure the [window bound](ExceptionWindow.lean) applies since $z\ge500B$, far above the lower endpoint. It gives $|P|\le 2e^V$ and $|Q|\le e^{2V}$ with $V\le p^{0.99/m}$ by (3). Consequently $L\le z$ and $M\le z^2 p^{0.99/m}$ in (1), using $\log(4P^2+16|Q|)\le\log32+2V$. These coarse estimates hold already for $z\ge10^{20}$. Since $D_0\ge p^{1/m}/4$, §4 gives
$$
 300MSL\le 1200 z^4 2^{\sqrt z} p^{1-0.01/m}<p-1.
$$
The final inequality uses $m\le z^{1/4}$ and $\log(2400)+4\log z+\sqrt z\log2<0.01 z^{3/4}$ for $z\ge10^{20}$. This contradicts (1).

This is a criterion for individual primes. There is no claim about how many primes in the window have a small odd part or any other specified support. Large dense supports can still make the exponent bound ineffective.

## 6. Checks

Run `python3 -B audit-orbit-scale.py` with SymPy installed. The [audit](audit-orbit-scale.txt) verifies the five cosets including the singleton at 65537, 858 sampling inequalities, 198 cyclotomic simultaneous approximations and 54 Laurent polynomial squares modulo the claimed power of two. For 16 examples at $1021,12289$ it computes the Lucas term independently by doubling, strips the discriminant and all lower ranks by gcd with the predecessor terms $U_{n/q}$ for primes $q\mid n$, and verifies that the remainder is an odd nonsquare. Using just those predecessors is sufficient by strong divisibility. The checks include positive and negative $Q$.

[OrbitScale.lean](OrbitScale.lean) imports the earlier dyadic build and checks the two trace identities, the collision inequality and the sampling budget. The subfield norm theorem, the passage to a square in the full field and the analytic estimates remain paper arguments.
