# From a totally positive ratio to a reciprocal trace

[Checked identities](QuarterPairing.lean) · [Earlier coefficient families](../sieve/common-quarter.md) · [Dyadic formula](../sieve/split-four.md) · [Joint bound](joint-bound.md)

**Paper lemma.** Suppose $P,Q$ are coprime nonzero integers with $\Delta=P^2-4Q>0$. Assume one of the following rows, and take $C$ positive in the given embedding.

| Coefficients | $C^2$ | Order $b$ of $Z^2$ | Primitive $n$th root $v$ |
|---|---:|---:|---:|
| $4\mid P,\ Q>0$ | $P^2/Q$ | $n$ | $Z^2$ |
| $P\equiv2\bmod4,\ Q<0,\ Q\equiv1\bmod4$ | $\Delta/(-Q)$ | order of minus a primitive $n$th root | $-Z^2$ |
| $P\equiv2\bmod4,\ Q<0,\ Q\equiv3\bmod4$ | $\Delta/(-Q)$ | order of minus a primitive $n$th root | $-Z^2$ |
| $P\equiv2\bmod4,\ Q>0$ | $P^2/Q$ | $n$ | $Z^2$ |
| $4\mid P,\ Q<0$ | $\Delta/(-Q)$ | order of minus a primitive $n$th root | $-Z^2$ |

In every negative row the order switch sends an odd $n$ to $2n$, an $n\equiv2\bmod4$ to $n/2$, and a multiple of four to itself. In particular one uses $a=1$ for odd $n$ and $a=0$ for $n\equiv2\bmod4$. In every row $C>2$ and $\nu_2(C)\ge1$. The first two rows have $\nu_2(C)\ge2$, the third gives $3/2$ and the remaining two give $1$. Indeed for negative $Q$ we have $C^2/4=(P^2/4-Q)/(-Q)$, with $Q$ odd. Set $D_0$ equal to the product of the odd primes of odd valuation in $C^2$, allowing negative valuations.

Take $n>12$, $b=2^a N$ with $N>1$ odd. Write $D=D_0/\gcd(D_0,N)$, $M=ND$, $e=\max(4,2^a)$, $S=\zeta_{2e}$, $t=\zeta_M$, $z=t^D$, $L=\mathbb Q(S,t)$ and $K=L^+$. The quadratic conductor formula gives $C\in K$. Let $Z=S^l z^j$ with $j$ prime to $N$ and $l=0,2$ when $a=0,1$ respectively, any odd $l$ when $a\ge2$. Define

$$
 T=Z+Z^{-1},\qquad Y=(2+T)(C+T)/T^2,\qquad x=(1+C/2)Z/T^2.
$$

At a failure, for every unit $V$ of $K$ the bit
$$
                \sum_{w\mid2\text{ in }L}[1+2x,V]_w
$$
is independent of $l,j$. Here $[\cdot,\cdot]_w$ denotes the additive quadratic Hilbert symbol. In the ring of integers modulo two at $w$ we have $x=(1+C/2)Z^3/(1+Z^4)$. In particular this statement handles the old index primes at orders $p^j$ and $2p^j$ without assuming $4\mid Q$.

## 1. Odd valuations

At every odd place of $K$ the ratio $(C+T)/(C+T')$ has even valuation, with primes above $Q$ giving zero. For the latter, $C^2$ has a pole by coprimality while every $T$ is integral.

For an odd rational prime $r\nmid Q$, use the block
$$
 B=P^2-Q(2+v+v^{-1})=|Q|(C^2-T^2)
$$
in $K_n=\mathbb Q(v+v^{-1})\subset K$. Its norm is $C_n=\Phi_n(\alpha,\beta)$ by pairing inverse roots for the Lucas roots $\alpha,\beta$. At most one prime of $K_n$ above $r$ divides a given $B$, and its residue degree is one. Indeed the vanishing prescribes a unique residue of the generator $v+v^{-1}$ of the integer ring, in the prime field. If $r\nmid n$, the order calculation at $r\mid C_n$ gives a first divisor off the discriminant with the full valuation in $U_n$. Failure therefore forces the valuation of each $B$ to be even in $K_n$, hence also in $K$. Where $T$ is a unit, $C+T,C-T$ cannot both vanish, so each valuation is even there.

If $r\mid n$ and $r\mid C_n$, the reduced root ratio has order $n/r^{v_r(n)}$. The [real return argument](../sieve/return-rank.md) rules out failure when this exceeds two. Thus the remaining cases have $n=r^j$ or $2r^j$ for some $j\ge1$. Here $K_n$ is totally ramified at $r$, so all conjugate blocks have the same valuation. Also $N=r^j$, $z$ reduces to one, and there is only one allowed $l$. The traces therefore have identical residues at the place under consideration. Where $T$ is a unit, either none of the $C+T$ vanish modulo the place, or all do and the partners $C-T$ are units. In both alternatives the valuations of $C+T$ are constant.

Finally $T=Z^{-1}(1+Z^2)$ is a nonunit at an odd place only if $-Z^2$ has order a positive power $r^j$ of the residue characteristic. Then $n=r^j$ or $2r^j$. With $\nu_r(r)=1$, we have $\nu_r(T)=1/\varphi(r^j)$, while $\nu_r(C)$ is a half-integer or an integer. They differ since $n>12$. Thus every $C+T$ has the same valuation, their common minimum. This proves the assertion at odd places.

## 2. A real square and a norm

All $Z$ have the same parity of $l$. Thus there is a root of unity $h\in L$ with $h^2=Z'/Z$ since the odd roots have square roots in the same group. Consequently
$$
 \frac{2+T}{2+T'}=\left(h\,\frac{1+Z}{1+Z'}\right)^2 .
$$
Inversion fixes the quantity inside parentheses, so this is a square **in $K$**. Therefore $Y/Y'$ has even valuation at every odd place. At real places $2+T$ is positive. The factors $C+T,C+T'$ have the same sign at any one embedding since the absolute value of the conjugate of $C$ exceeds two. Thus the ratio is totally positive even if $C$ itself has negative conjugates.

At dyadic places $T$ is a unit since $Z$ reduces to a primitive root of odd order $N>1$. Write $r=1/T$ and $c=C/2$ locally. Then
$$
       Y=(1+2(1+c)Zr^2)(1+2(1+c)Z^{-1}r^2)+4(cr^2-(1+c)^2r^4).
$$
This makes $Y$ a unit congruent modulo four to the relative norm of $1+2x$. A unit congruent to one modulo four pairs trivially with every unit, by the split or unramified quadratic equation $X^2-X-(u-1)/4=0$. Pair $Y/Y'$ with $V$ by reciprocity over $K$ and transfer the dyadic norms to $L$, counting both places when the extension splits. The claimed common bit follows. Finally $(Z+Z^{-1})^2=Z^2+Z^{-2}$ modulo two gives the displayed formula for $x$.

The multiplier $1+C/2$ modulo two is $1$ when $\nu_2(C)\ge2$. When $\nu_2(C)=3/2$ it is $1+S^{e/4}+S^{-e/4}$ by the same computation as in §3 below. For $\nu_2(C)=1$ it is $1+S^{e/2}$ if $C^2/4\equiv3\bmod4$, and zero if $C^2/4\equiv1\bmod4$. The former case occurs for positive $Q\equiv3\bmod4$ with $P\equiv2\bmod4$. In the latter case the bit vanishes identically, including in the last row.

**Limits.** For $N=1$ the dyadic unit argument does not apply. The proof relies on the earlier paper result for real returns. The test requires a further nonconstancy argument to imply a witness.

## 3. Audit of the dyadic reduction in the joint bound

For the original [joint bound](joint-bound.md), all rows have $4\mid Q$ and use the separate [square criterion](https://github.com/iandoxsee/lucas-primitive-divisors/blob/0d142e6cf3626fc67875929f382d84b9d30c654e/docs/square-criterion.md). In its row three, a pole of the normalized coefficient at an odd prime forces that prime to divide $P+2v$, hence $\Delta$. Such a prime cannot divide $C_n$ at failure since its reduced ratio would have order one and the square criterion excludes index primes. This justifies the fixed negative valuation in that row.

For $N,D>1$ the quotient $V=t^{(1-D)/2}(1-St^D)/(1-St)$ is fixed by inversion. Both binomials are units by their orders. In reducing the norm input, complex conjugation sends $c$ to $\operatorname{sign}(c^2)c$, so the omitted product term is divisible by four even in the negative row. For a dyadic rational unit $u\equiv1\bmod4$, either square root has reduction one modulo two by solving $X^2-X=(u-1)/4$ in the unramified closure. A factor of $i$ treats $u\equiv3\bmod4$ and multiplying $\sqrt2$ by $i$ preserves its reduction. This gives the same reduced coefficient at all odd embeddings. In the $t^D$ binomial both the input monomial and the denominator then depend only on $t^D$, and the $\varphi(D)$ primitive lifts cancel in characteristic two. The denominator stays invertible since $N>1$. These checks explain why the changed unit still yields (2).

[QuarterPairing.lean](QuarterPairing.lean) checks the identities for the real square, conjugation, norm error and binary input in arbitrary commutative rings with the indicated inverses. The valuation arguments and number field theorems above remain on paper. Rebuild with Lean 4.24.0 using `lean -DwarningAsError=true QuarterPairing.lean`.
