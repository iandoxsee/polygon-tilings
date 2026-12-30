# Five quartic curves suffice at 40 and 60

**Proof draft for review.** In the [quartic proof](forty-sixty.md) the real signs at conductor 60 already rule out two of the seven elliptic curves. A direct two-unit calculation also handles the omitted parity at 40. This leaves the three curves at 20 with twists $1,c,c-1$ and the two at 30 with twists $c,c-1$. The rank and local tests for these five curves are unchanged.

## One test at 60
![The two negative signs of the unit straddle the forced split.](fewer-twists.svg)

Retain the notation of [§1 of the original argument](forty-sixty.md#1-the-possible-square-classes). Write $H=P^2-2Q$. For the four real conjugates $\theta=1/(2+\xi_{30})$ of $c$ the required squares are
$$
 t(\theta)(H^2\theta-Q^2),\qquad \xi_m=\zeta_m+\zeta_m^{-1}.
$$
These factors are nonzero by nontorsion. The four $\theta$ are positive, with some below one and some above one, as one sees at the embeddings $1$ and $13$ modulo 30.

First, $t(c)=c(1-c)$ is impossible. At the smallest $\theta$ the square condition gives $H^2\theta>Q^2$, whereas at the largest it gives $H^2\theta<Q^2$.

Now consider $t(c)=-1$, which survived the dyadic table only when $4\mid Q$ or $P$ is even. Every $H^2\theta-Q^2$ would be negative. Return to conductor **60**, write $z=\zeta_{60}$ and set
$$
 A_j=H-Q(z^j+z^{-j}),\qquad A=A_1.
$$
Each product $A_j A_{30-j}$ is $H^2-Q^2(2+z^{2j}+z^{-2j})$. This equals $(H^2\theta-Q^2)/\theta$ for the corresponding conjugate and is negative. In increasing order
$$
 J=(1,7,11,13,17,19,23,29)
$$
the eight signs must therefore split four and four. As the cosine decreases on this half-circle, the first four agree and the last four have the opposite sign.

At failure every odd valuation of $A$ in the real field of conductor 60 is even. Its norm is $\Phi_{60}(\alpha,\beta)$ and an odd prime dividing it avoids $Q$, so the residue of the integral generator $z+z^{-1}$ is determined in the prime field. This gives a unique contributing degree-one place, as in the quartic proof. If $4\mid Q$ then $A\equiv1\bmod4$. For even $P$, divide $A$ by $\lambda(2+z+z^{-1})$ with $\lambda=\pm1$ congruent to $-Q$ modulo four. The denominator is a unit of constant sign since its norm is $\Phi_{60}(-1)=1$ and $2+z+z^{-1}$ is totally positive. Either way the adjusted element is one modulo four.

Pair it by quadratic Hilbert reciprocity with the real unit
$$
 E_{13}(z)=z^{-6}(1-z^{13})/(1-z).
$$
The signs of this unit are $(-1)^{\lfloor 13j/60\rfloor}$, negative exactly at 7 and 17. One is in each half of the list. Thus the real contribution is negative even after the possible overall sign change. The odd local contributions are trivial by even valuations and the dyadic contributions are trivial by the split or unramified criterion for units congruent to one modulo four. This contradiction excludes the twist $-1$.

## Two tests at 40

For $Q\equiv2\bmod4$, work as in the [independent calculation](independent-4060.md#a-three-unit-test-for-the-omitted-class-at-40). Here $z=\zeta_{40}$, $A=H-Q(z+z^{-1})$ and $D=5-2(z+z^{-1})$ is totally positive. We have $A/D\equiv1\bmod4$ at two and $D$ has prime norm $\Phi_{40}(2)=61681$. At a prime over this norm set $z=2$. Pairing $A/D$ with $E_r=z^{(1-r)/2}(1-z^r)/(1-z)$ gives
$$
 (-1)^{\sum_{j\text{ in negative prefix of }A}\lfloor rj/40\rfloor}
 =
 \left(\frac{2^{(1-r)/2}(2^r-1)}{61681}\right).
$$
Indeed the odd valuations of $A$ are even by the same norm and degree-one argument. Only the prime of $D$ contributes. For $Q<0$ all $A_j$ are positive, and for $Q>0$ the negatives form a prefix of $1,3,7,9,11,13,17,19$ by monotonicity.

| $r$ | Negative positions by embedding label $j$ | Character | Allowed prefix lengths |
|---:|---|---:|---|
| 9 | 7, 17 | $+1$ | 0, 1, 2, 7, 8 |
| 13 | 11, 17 | $-1$ | 5, 6 |

There is no common length. Euler's criterion reduces the two character calculations to modular exponentiation. These tests are valid for both root types.

The [finite check](audit_fewer_twists.py) verifies the identities, characters, signs and excluded prefix patterns. The reciprocity and global descent inputs remain paper arguments. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs and checks.
