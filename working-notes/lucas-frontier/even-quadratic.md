# Nonsquare second coefficients at even multiples of D

**Proposed proof for review.** In the [odd-multiple setting](quadratic.md), take $4\mid P$, $Q=h^2D$ with $h$ odd, $D>1$ squarefree and $D\equiv1\bmod4$, $\gcd(P,Q)=1$ and $|P|>2\sqrt Q$. We propose a witness at **every even multiple $n$ of $D$**. Normalize $P>0$ and set $H=|h|\sqrt D$. We use the notation and the path obstruction of [the even square case](even-indices.md), including its $F_M$, real unit $E_M(x,u)$, $\zeta=\exp(2\pi i/M)$ and $\xi=\zeta+\zeta^{-1}$. Write $K_t=\mathbb Q(\zeta_t+\zeta_t^{-1})$.

The additional sign in the real comparison comes from the action on $H$. We compute it by grouping embeddings with the same restriction to the odd part. This version incorporates a separate review, including the exception to norm positivity at a reduced conductor.

Write M=2n=2^b d, b≥2, d odd, D|d. One can first sample by the odd factor d/rad(d), as in [§1 of the odd case](quadratic.md). This preserves 4|P, the squarefree part of Q and the direction of witness transfer, since all primes of the removed factor occur in the retained index. The sign computations below also work before this sampling. We use χ for the additive bit of the even quadratic character of D.

## The trace and the unique prime

Take B=P+Hξ, H=|h|√D. The automorphism j=1+M/2 fixes H and negates ξ. The fixed subfield is K_{M/2}, since ξ²−2=ξ_{M/2} and the extension has degree two. The relative norm is P²−2Q−Qξ_{M/2}. Taking the remaining norm gives A_n by inverse pairing of primitive nth roots.

At a prime over ℓ dividing B one has ℓ∤Q. The trace ξ²=P²/Q in the residue field fixes the residue of H uniquely because H belongs to the integer ring of K_{M/2}, namely Z[ξ²−2]. Hence ξ=−P/H also has a unique residue in F_ℓ. This proves both uniqueness and degree one of the prime dividing B. In particular the apparent ambiguity between z and −z after taking a square root of the characteristic-root ratio does not create two prime ideals. The reduced ζ has order e=M/ℓ^{v_ℓ(M)}, and e|ℓ±1 by this trace calculation. The ratio of the reduced characteristic roots has order e/2. Thus failure gives the usual square-ideal conclusion with a possible extra odd prime above q, the largest odd prime divisor of M. It requires q∤D since q∤Q. Consequently the reduced conductor e in the extra-prime case is a multiple of 4D, and neither e/4 nor e/2 is a unit. Compare B with Hξ against E by Hilbert reciprocity. The dyadic contribution is trivial because H and ξ are dyadic units and $B/(H\xi)\equiv1\bmod4$. At infinity the negative signs of Hξ add the bit
$$
 C=\sum_{0<j<M/2,\ (j,M)=1}\chi(j)\left(\lfloor jxu/M\rfloor-\lfloor jx/M\rfloor\right)\pmod2
$$
to $F_M(xu)-F_M(x)$. We show below that the entire finite contribution vanishes under failure, forcing the floor difference to equal C.

## One fiber identity

Let E_j(x,u) denote the jth real embedding of E_M(x,u), x odd and u an odd unit modulo M. Put L=2^{b−1}. For each 0<i<d/2 with (i,d)=1 set j₀=d−2i. A complete fiber of real embeddings over the class of ±2i modulo d consists of the indices

    j_t = j₀ + 2d t,       0≤t<L.

They are odd, distinct even up to signs because d>1, and the sign of a real embedding is unchanged on replacing j by −j. Multiplying the Laurent expressions gives

    ∏_t E_{j_t}(x,u)
       = (−1)^{x(1−u)/2} E_{2d,j₀}(x,u)
       = cos(π xui/d) / cos(π xi/d).

Indeed the numerator factors 1−ζ^{j_t xu} multiply to 1−ζ_{2d}^{j₀ xu} because xu is odd and L is a power of two. The same holds in the denominator, which is nonzero. The monomial correction comes from Σj_t = L j₀ + dL(L−1). In the sine ratio at conductor 2d the signs from the odd multiples of π/2 cancel this correction exactly.

Write r_i(x)=z_d(xi) and h_i=(xi−r_i(x))/d. The fiber sign bit is

    h_i(xu)−h_i(x) ≡ r_i(xu)+r_i(x) mod 2.

There are three immediate consequences.

* N_{K_M/Q} E_M(x,u)=+1 whenever d>1. Indeed multiplication by u permutes i modulo signs, hence the sums of the two centered residues have identical parity. The norm is a rational unit.
* Whenever xu≡x mod d, each fiber product is positive. This suffices for the entire b≥3 argument. It does not require dividing by x modulo d.
* For arbitrary u the character correction C equals

    Σ_i χ(2i)(r_i(xu)+r_i(x)) ≡ χ(u) Σ_i r_i(x) mod 2,

  by the same permutation and evenness of χ. In particular this formula holds for b=2 as required.

In fact C vanishes for all u if d has at least two distinct prime factors. To see this put g=(x,d), t=d/g. If t=1 all r_i vanish. Otherwise the absolute values |r_i| are g times the positive representatives at t, each with multiplicity φ(d)/φ(t). If a prime of d is absent from t, that multiplicity is even. If all primes remain, the representative sum at t is

    Σ_{v|t} μ(t/v)(t/v)(v²−1)/8.

Its parity is zero because the bit (v²−1)/8 mod 2 is additive under multiplication of odd integers. On the support of μ(t/v) this is affine in the subset bits for the distinct prime divisors of t, and summing the affine function over at least two bits gives zero.

## The finite reference and the only norm pitfall

The norm assertion is false at pure dyadic reduced conductors for unrestricted u. For example E_8(1,3)=1+√2 has norm −1. This can arise on reducing M=40 at 5 with D=5. Here 3 is a permitted unit modulo 40. The failure is harmless by an even valuation.

At primes dividing ξ the only possibility is M=4p^a with odd prime p. Impose u≡1 mod 8 for b=2. The reduction of ζ has order 4, so E reduces to 1.

For the factor H at an odd rational prime ℓ, there are three cases.

1. If ℓ∤M, then ℓ∤D and K_M is unramified at ℓ. The local valuations of H are all v_ℓ(h), and the product of the corresponding quadratic residue symbols is the symbol of the rational norm of E to that exponent. This is 1 by the fiber identity.
2. If ℓ|M, write M'=M/ℓ^a with a=v_ℓ(M). The extension K_M/K_{M'} has degree φ(ℓ^a) and is totally ramified above ℓ. Indeed in the full cyclotomic field the inertia group acts arbitrarily on the ℓ-part and trivially on the prime-to-ℓ part. Its image in the real field has the same size since M'≥4 and complex conjugation is not in this group. The common valuation of H is φ(ℓ^a)v_ℓ(h)+[ℓ|D]φ(ℓ^a)/2. If M' has an odd part >1, reduce E to E_{M'}(x,u) in the unchanged residue fields. Explicitly use ζ'=ζ^{ℓ^a s} with ℓ^a s≡1 mod M', so ζ and ζ' have the same reduction at all primes above ℓ. Since K_{M'} is unramified at ℓ, multiplying the symbols gives the symbol of its full real norm, again 1.
3. If M' is pure dyadic then D=ℓ, forcing ℓ≡1 mod 4. The common valuation above is even. No reduced norm formula is required here.

The norm-to-symbol step in the unramified field follows by taking the product of residue field norms modulo ℓ, then using the compatibility of quadratic characters with finite-field norms. Thus the entire reference contribution is trivial. In particular there is no residue sign left over from a rational factor of h.

## The possible extra prime

If q occurs, replace x by q^a x, a=v_q(M). This raises the reduced unit to a Frobenius power, preserving the residue symbol. The upper-quarter difference then vanishes by interval cancellation at e=M/q^a, since q≡±1 mod e. The character correction vanishes too, either by the fiber multiplicity q^{a−1}(q−1) over e, or by the general composite-odd-part formula above. The reference contribution is trivial at the new argument as well. By reciprocity at the new argument, the old symbol was therefore trivial already. No exceptional order 4 is possible because D|e.

## Consequences for the two proof branches

For b≥3, at the sampled squarefree level, F_M(x')=F_M(x) for all odd x'≡x mod d. Choose u≡1 mod d with xu≡x' mod 2^{b+1} by CRT. Thus xu≡x' mod 2M, and the character vanishes fiber by fiber. If one instead descends from unreduced d by replacing x with (d/rad(d))x, congruence modulo rad(d) becomes congruence modulo d after multiplication, as needed. The interval cancellation preserves this restricted difference law.

This is exactly the invariance needed for h=[[1,0],[2d,1]]. In the edge calculation r=(e,d) is unchanged when e is increased by 2d a'. The moved x and x' are both zero modulo r. They agree modulo d/r since c is unchanged modulo d and e/r is unchanged modulo d/r. As d is squarefree they agree modulo d. The rest of the signed path and modular argument only uses this one change in the floor function. Also the troublesome half-integral 2dR case in the square proof cannot arise here, since D|d and D≡1 mod 4 force 4|φ(d).

For b=2, take x,u≡1 mod 8. As in [§2 of the even square case](even-indices.md),

    F_{4d}(xu)−F_{4d}(x) ≡ B_d(1,xu)−B_d(1,x) mod 2.

Since B_d(1,x)=−B_d(2x,1) exactly, and B_d(y,2)=B_d(y/2,1), the odd upper-quarter difference at y=4x modulo d is the same bit. Indeed the term −2B_d(y,1) has zero difference modulo two since differences at a fixed gcd are integral at two. Lifts x,u≡1 mod 8 permit all residue classes of x and all units u modulo d. For composite squarefree d the bit is zero, giving (A) with ε=0. For d=p prime we have D=p and the bit at nonzero x is χ_p(u)(p²−1)/8 mod 2. This is precisely (A) with a fixed ε. Both contradict [the odd-level argument](even/all-odd.md). At p=5 specifically, odd-level F_5(7)=2≡0 but χ_5(7)=1 and ε=1. There is no exceptional index in this branch.

## Checks and status

The exact-integer script [extendcheck.py](review/even-tests/extendcheck.py) checked 23,310 choices of b,d,D,x,u, including nonsquarefree odd parts, nonunit x, and unrestricted odd u. It verifies the fiber sign, the norm sign, the character identity and the stronger composite vanishing, and checks the pure dyadic counterexamples separately. These checks support the formulas. This is an audit of the extension and relies on the underlying square-case proofs for the final contradictions.
