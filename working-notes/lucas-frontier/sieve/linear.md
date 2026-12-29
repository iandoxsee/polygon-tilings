# A sharp linear threshold at prime powers

Proof draft for independent review. Ian Doxsee used Astra 6.3 extensively. This is a consequence of the linked sign arguments, with their arithmetic inputs, and is not a formal verification.

Let $P,Q$ be coprime nonzero integers with $P^2<4Q$ and nontorsion characteristic-root ratio. Put
$$
 U_0=0,\quad U_1=1,\quad U_{j+2}=PU_{j+1}-QU_j,
 \qquad V_0=2,\quad V_1=P,\quad V_{j+2}=PV_{j+1}-QV_j.
$$
A witness at index $n$ is a prime outside the discriminant that first divides $U$ at this positive index and does so to odd order.

**Proposed corollary.** For every prime power $N>13Q/2$, both $N$ and $2N$ have witnesses. The constant $13/2$ cannot be decreased in this uniform strict inequality. This statement concerns complex roots and these two families of indices.

![The sequence at the sharp boundary and the next three primes.](linear.svg)

For additional powers of two see [the two-exponent bound](mixed-binary.md).

## From angles to integers

Normalize $P>0$ by alternating signs and put $x=\arccos(P/(2\sqrt Q))/\pi$. Nontorsion gives $Q\ge2$, since $P=Q=1$ gives roots of unity. Thus $N\ge16$ in the claimed range.

First take $P$ even or $4\mid Q$. The [odd-base cutoff argument](lifted-digits.md) and [base two](two-base.md) show that failure requires the angle to be within $1/N$ of an endpoint of $(0,1/2)$. At $2N$ for an odd base the angle is reflected, and for base two the conductor doubles. But
$$
 \min(x,1/2-x)\ge
 \frac{\min(P,\sqrt{4Q-P^2})}{2\pi\sqrt Q}
 \ge \frac1{2\pi\sqrt Q},
$$
by $\sin t\le t$. This contradicts $N>13Q/2$.

Next let $PQ$ be odd. Put $(x_0,\kappa)=(1/3,1)$ if $Q\equiv1\pmod4$, and $(1/6,3)$ otherwise. The same cutoff results give $|x-x_0|<2/N$ at failure. At twice an odd prime power the two angles are both complemented about $1/2$, so their distance stays the same. The case $Q\equiv3\pmod4$ at base two is already excluded. The function $4\cos^2(\pi t)$ has derivative of magnitude at most $4\pi$, and $P^2-\kappa Q$ is a nonzero multiple of four. Nonvanishing follows from nontorsion. Thus
$$
 |x-x_0|\ge\frac{|P^2-\kappa Q|}{4\pi Q}
 \ge \frac1{\pi Q}.
$$
Again this is impossible since $2\pi<13/2$.

## The small table and the endpoint

When $Q\equiv2\pmod4$, use the [prime-power result](digits.md) for $N\ge25$ and $N=16$, using the next power at base two. If $13Q/2<N<25$ then $Q=2$, $P=1$. The remaining prime powers are the following primes.

| $p$ | $U_p$ | $V_p$ |
|---|---:|---:|
| 17 | 271 | $-101$ |
| 19 | $-457$ | $-797$ |
| 23 | 967 | $-5197$ |

These follow directly from the two recurrences. All six absolute values are nonsquares and coprime to $2p(P^2-4Q)$. A prime of odd valuation in the first column of terms gives order $p$ for the reduced root ratio. In the second it gives order $2p$ since the $p$th power is $-1$ and order two would force a divisor of $P=1$. The valuation in $U_{2p}=U_p V_p$ is unchanged.

At equality take $P=1$, $Q=2$, $N=13$. This pair is admissible since the sum of the root ratio and its inverse is $P^2/Q-2=-3/2$, not an algebraic integer. The terms $U_1$ through $U_{13}$ are
$$
 1,1,-1,-3,-1,5,7,-3,-17,-11,23,45,-1.
$$
There is no witness at 13. This single example establishes sharpness of the stated coefficient, without asserting that the bound is optimal for any other fixed sequence.
