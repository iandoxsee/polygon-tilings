# A limitation of cancelling shorter lists one position at a time

**Proof draft.** Keep the notation of [the endpoint proof](rough-lift.md). Put
$G_c(z)=[|z|_2<c]$, where the bars mean distance to the nearest even integer. All sums of bits are modulo two. Let $\beta=r/d$ be reduced with $0<r<d$, $r$ odd and $d=2^l f$ with $f>1$ odd. Let $Y\ge1$ be an integer.

Take any finite list of pairs $(L,\lambda)$ of positive integers. Write $L=2^i h$, $h$ odd, and $a=(y,h)$. For each odd $1\le y\le Y$, consider the bit
$$
  G_{1-|(L/a)\beta|_2}(\lambda y x/a).
$$
This is the complementary bit left by a lift when $y$ is allowed to share odd factors with $L$. Indeed the step through the lifts now visits $L/a$ positions with multiplicity $a$ odd. Dividing the lifted residues and modulus by $a$ gives the original calculation with $L/a,y/a$. The formula for $L=1$ uses the same reflection as in the [dyadic calculation](rational-lifts.md). We even allow formal bits for odd $L>1$ here.

Suppose all $h\le Y$. If the sum of these bits equals $G_\beta(yx)$ up to a constant depending on $y$, for every such $y$ and every real $x$ away from the finitely many boundaries per period, then **there is a positive $j$ such that**
$$
             2^j\equiv\pm1\pmod f,\qquad
             2^{l+j}\le\max_{(L,\lambda)}\max(L,\lambda).
$$
The number of lifts is unrestricted. Thus using many small odd multipliers cannot circumvent the doubling condition by pointwise cancellation of this kind. The proof does not apply to an identity required only after summing over the list, or only for selected values of $x$.

![Projecting three odd parts onto their fully divided forms](barrier.svg)

## 1. Simultaneous divisor projection

At row $y$ substitute $x=z/y$. For a fixed pair the resulting bit depends on $y$ only through $(h,y)$. It can therefore be expanded as a binary linear combination of $[b\mid y]$ for $b\mid h$, with coefficients that are functions of $z$. Indeed the matrix of divisibility for the divisors of $h$ is triangular with diagonal ones.

On the rows indexed by odd $y\le Y$ define a linear functional sending **each** column $[b\mid y]$, for odd $b\le Y$, to one. The same triangularity guarantees existence. This preserves the target since its column is constant. On each summand the effect is to evaluate it at $y=h$. This works simultaneously even if the least common multiple of the odd parts exceeds $Y$. The proposed identity now reads, modulo constants,
$$
             G_\beta(z)=\sum G_{1-|2^i\beta|_2}(\lambda z/h).
$$

## 2. A basis detected by jumps

Take $H$ to be the least common multiple of the $h$ and set $z=Hw$. Expand each term to frequencies with odd multiplier $m$ by repeated use of
$$
           G_c(2u)=1+G_{c/2}(u)+G_{1-c/2}(u).
$$
All resulting terms are of the form
$$
              G_{A/(2^k f)}(m w),\qquad m\text{ odd},\quad k\ge0,
$$
with the fraction reduced in $(0,1)$. These functions are linearly independent modulo constants, including when $m$ shares a factor with $f$.

To see this, choose the largest $m$ still present after identical terms have cancelled. Every term at this multiplier has a jump at
$$
                  w/2=(A+2^{k+1} f n)/(2^{k+1} f m)
$$
for a choice of integer $n$ making the numerator prime to $m$. Such $n$ exists by avoiding at most one class for each prime dividing $m$ and using the Chinese remainder theorem. The odd part of the reduced denominator of $w/2$ is exactly $fm$, since $(A,f)=1$. A jump at smaller odd multiplier $m'$ would require $fm\mid fm'$, impossible. At the same multiplier distinct thresholds have disjoint jumps. Thus the jump survives, a contradiction.

## 3. Which term can supply the target?

The target is itself a basis element at multiplier $H$. A summand can supply it only if $\lambda H/h=2^s H$ for some $s\ge0$, or $\lambda=2^s h$. At the point $w=\beta/H$ a jump of this summand is necessary. Thus for some sign
$$
                       2^s r\equiv d\pm2^i r\pmod{2d}.
$$
If $s=i$, one sign gives $0\equiv d\bmod 2d$ and the other forces $f\mid2^{i+1}r$, both impossible. Otherwise comparing the powers of two in $r(2^s\mp2^i)$ and $d$ gives $\min(i,s)=l$. Reduction modulo $f$ gives $2^{|i-s|}\equiv\pm1\bmod f$. Finally $\max(L,\lambda)=h2^{l+|i-s|}$ for this term.

The size threshold is sharp in this formal model. For any such $j$ use the dyadic complementary terms $L=\lambda=2^i$ for $i<l$ and end at $L=2^{l+j},\lambda=2^l$. The doubling identity above telescopes, and $|2^j r/f|_2=1-|r/f|_2$. This is the standard synthesis in [the earlier proof](moving-lifts.md).

The [audit](audit_barrier.py) checks the projection, the lift formula and the necessity criterion on finite instances. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification.
