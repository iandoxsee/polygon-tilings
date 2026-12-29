# When the unit filter preserves a doubling test

Removing multiples of a new prime $q$ replaces a parity count by its sum with a translate. If that translate generates doubling up to sign, an odd cycle prevents the two counts from cancelling everywhere. This gives a version of [the dyadic obstruction](dyadic-lean.md) with **all** nonunits removed and no bound on the number or exponents of the extra primes.

## The checked statement

Let $p\ge7$ be prime, $M=2pB$ with $B>0$ and $3\nmid B$, and $c=3$ or $6$. Assume

1. $2^h=\pm1\bmod p$ for some odd positive $h$. This holds, for instance, when $p\equiv3\bmod4$ by taking $h=(p-1)/2$.
2. For each prime $q\mid B$ other than $2,p$, some power of $q$ equals $\pm2\bmod p$. The exponent may depend on $q$.

For least nonnegative residues define
$$
 J_p(y)=[p<3(y\bmod p)<2p],\qquad
 W(x)=\sum_{1\le j,\ cj<M,\ \gcd(j,M)=1} J_p(xj)\pmod2.
$$
Then there exists $0<x<p$ with $W(2x)\ne W(x)$. This is `unit_nonperiod` in [DyadicSieve.lean](DyadicSieve.lean). The stronger `unit_detects` permits any further finite sequence of replacements $f(x)\mapsto f(x)+f(rx)$ for nonzero residues $r$ with some power equal to $\pm2$. These include $q^{-1}$ for the extra primes in hypothesis 2.

For example, at $p=7$ any collection of extra primes other than $3$ with residues $2,3,4,5$ modulo seven meets the hypotheses. The collection can vary freely among those primes.

![The test at 7 changes under doubling after excluding multiples of 5 and 11, but vanishes when multiples of 13 are also excluded.](dyadic-sieve.svg)

## Proof

Write $T_q f(x)=f(qx)$. Initially retain all odd positions prime to $p$. By [folding the cutoff](dyadic-lean.md#from-ordinary-prefixes-to-odd-positions), the initial count $F_B$ is the parity over the odd positions through $\lfloor p/3\rfloor$ if $c=6$ and $B$ is odd, and through $\lfloor2p/3\rfloor$ otherwise. Hence $F_B=F_{B/q}$ whenever $q$ is an extra prime. In each case the dyadic test shows $F_B$ changes under doubling.

Now exclude multiples of an extra prime $q$. Writing $j=qi$ gives a count at $B/q$ with argument $qx$. All previous exclusions remain unchanged because their primes differ from $q$. Induction on the set of excluded primes therefore gives
$$
 W=\prod_{q\mid B,\ q\ne2,p}(1+T_q)F_B
$$
with each distinct extra prime used once. The product formula itself needs neither orbit hypothesis.

All these functions satisfy $f(-x)=f(x)$. Suppose one factor $1+T_q$ restores doubling invariance and put $g(x)=f(2x)+f(x)$. Commutativity gives $g(qx)=g(x)$. By hypothesis 2 and symmetry, $g(2x)=g(x)$, so $f(4x)=f(x)$. Writing $h=2k+1$ in hypothesis 1 now gives
$$
 f(2x)=f(4^k\cdot2x)=f(\pm x)=f(x).
$$
Thus $f$ already had doubling invariance. Applying the contrapositive at each step proves the claim.

## Where the hypotheses matter

* If $q=\pm1\bmod p$, its factor vanishes on every even function. This explains the last row in the picture.
* With $p=17$, $B=19\cdot53$ and $c=3$, both extra primes equal $2$ modulo $17$, but the order of $2$ up to sign is four. Here $F_B=(1+T_2)P_{\lfloor p/3\rfloor}$ by the same folding identity. Thus $(1+T_2)W=(1+T_2)^4P_{\lfloor p/3\rfloor}=0$, since $2^4=-1\bmod17$. This example shows that hypothesis 2 alone would be insufficient.

## Application to a wrong interval in the Lucas argument

**Paper proof for review.** Keep the two hypotheses of the checked statement. Set $N=2M$, take coprime nonzero integers $P,Q$ with $P^2<4Q$ and $Q\not\equiv2\pmod4$, and assume the root ratio is nontorsion. Put
$$
 \rho=\pi^{-1}\arccos(|P|/(2\sqrt Q)).
$$
Use $U_0=0$, $U_1=1$, $U_{k+2}=P U_{k+1}-Q U_k$. A failure at $N$ means that no prime outside $P^2-4Q$ divides $U_N$ to odd order and first appears there. At such a failure the prefix $j<N\rho$ on unit positions $0<j<N/2$ **cannot** equal the following prefix on those same positions.

| Coefficients | Excluded prefix |
|---|---|
| $PQ$ even | $j<N/4$ |
| $PQ$ odd and $Q\equiv1\pmod4$ | $j<N/6$ |
| $PQ$ odd and $Q\equiv3\pmod4$ | $j<N/3$ |

The point is to remove the extra primes **after** using the symmetry of a wrong choice. Summing over all lifts too early would count each equal pair twice and give no information.

**Local terms.** Use [the comparison with the reference element](class-growth.md#1-from-failure-to-unramified-classes). An odd prime $q$ of the index other than $p$ cannot contribute an odd valuation at failure. Indeed the order condition would require $p\mid q\pm1$, contradicting hypothesis 2. The reference has no odd prime divisor, since removing any one odd prime leaves the order divisible by four, hence not dividing six. The reference and the Lucas element are units at two because the odd part of $N$ is divisible by $p\ge7$.

Write $H=N/p^{v_p(N)}$. Choose a positive $r\equiv1\bmod 2H$, $r\equiv3\bmod p$. This is prime to $N$. The unit
$$
 E_r(z)=z^{(1-r)/2}\frac{1-z^r}{1-z},\qquad z=\zeta_N,
$$
and all its conjugates reduce to one over $p$ because the reduced root has order $H\ge4$. Thus any remaining odd valuation contributes trivially. The comparison quotient is one modulo four at two, so reciprocity gives orthogonality of its sign vector to every translated signature of $E_r$.

**Descend the discrepancy.** The Lucas element $P^2-2Q-Q\xi$ at $\xi=2\cos(2\pi j/N)$ is negative for $j<N\rho$. For even product the reference has constant sign. For odd product the reference is $-1-\xi$ when $Q\equiv1\pmod4$ and $-1+\xi$ otherwise. Their negative sets are respectively $j<N/3$ and $j>N/6$.

For even product the proposed wrong choice gives the quarter prefix up to a constant. Add its translate by three, a unit since $3\nmid N$. This preserves orthogonality and removes the constant. Both quarter indicators reverse under $j\mapsto M-j$, so their sum is unchanged. On $0<j<M/2$ it is $[j>M/6]$. For odd product the discrepancy up to a constant is $[N/6<j<N/3]$. It is already unchanged and restricts to $[j>M/3]$. These are precisely the fibers over the real field of conductor $M$. The paired elements are distinct because $M/2$ is a nonunit.

**Norm and remaining primes.** Pairing the signatures at $N$ therefore gives the signature at $M$ of the relative norm, which is $E_r(\zeta_M)$. Now sum the translated tests over the kernel of restriction from $M$ to $p$. For a prime $\ell$ removed from the conductor, multiplying over all $\ell$ lifts gives the same expression one level down. Indeed the numerator and denominator follow by multiplying $1-z$ over the lifts, and $r$ permutes the lift parameters. The monomial contributes no extra sign since $r\equiv1\bmod4$. When removing the last copy of $\ell$, omit the one nonunit lift, dividing by the translate at $\ell^{-1}$ in the lower conductor. These calculations apply to real fields by choosing lifts of a fixed residue downstairs, one per opposite pair in the fiber. They include the last factor two, when the real field does not change.

At $p$, $r\equiv3\bmod 2p$ gives exactly the sign $J_p$. Consequently the norm signature at multiplier $u$ and position $j$ is
$$
 (1+T_{2^{-1}})\prod_{q\mid B,\ q\ne2,p}(1+T_{q^{-1}}) J_p(uj),
$$
with the operators acting on $u$ modulo $p$ and the product over distinct extra primes. Its sum over all unit positions up to sign at $M$ is zero. Indeed inverse doubling modulo $p$ lifts to a unit modulo $M$ and so permutes the positions up to sign. We may complement the discrepancy to the lower prefix $j<M/c$ with $c=6$ for even product and $c=3$ for odd product. Orthogonality now says that the product of the extra factors applied to $W$ is invariant under inverse doubling, hence under doubling. This contradicts `unit_detects` and proves the exclusion.

This extends the wrong-choice argument of [§3](mixed-binary.md#3-project-the-wrong-choice). It still requires a separate proof that a failed index with the extra odd primes has only the two interval choices at the preceding descent step. The general witness assertion does not follow from this exclusion.

## Verification

[The direct check](audit_dyadic_sieve.py) compares integer sine-sign sums at $N$ with the formula at $p$ for both cutoffs, using one lift per opposite pair at $M$. It also checks the displayed examples. Run `python3 audit_dyadic_sieve.py | diff - audit_dyadic_sieve.txt` to reproduce [the 2,144 comparisons](audit_dyadic_sieve.txt). These checks concern the projection, not the reciprocity input.

Run `bash verify_dyadic_sieve.sh | diff - dyadic-sieve-lean.txt` here with the repository's Lean 4.24.0 setup. [The script](verify_dyadic_sieve.sh) rebuilds the dependencies in a temporary directory. [The recorded output](dyadic-sieve-lean.txt) lists seven declarations using only propositional extensionality, classical choice and quotient soundness.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the arguments, formalization and checks.
