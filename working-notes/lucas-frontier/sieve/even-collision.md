# Recovering a projection lost at an even-order collision

**Proof draft for independent review.** Keep the odd-coefficient hypotheses of [the projection result](wrong-anchors.md). Thus $P,Q$ are odd and coprime, $P^2<4Q$, the root ratio is nontorsion, $7\le p<q$ are primes with $q\not\equiv\pm1\bmod p$, $m=pq$, $N=p^a q^b$ with $a,b\ge1$. A witness is a prime outside the discriminant first appearing at the indicated index to odd valuation.

Fix $\eta>0$. Take either prime $t\ge m^\eta$, calling the other $u$. Write $h=(t-1)/2=2^v e$ with $e$ odd. Require a power of two congruent to $-1\bmod e$, allowing modulus one. The only separation needed is automatic here, namely
$$
                       u\not\equiv\pm1\bmod t .
$$
Then for sufficiently large $m$ in terms of the fixed parameters there are witnesses at $N$ and $2N$ if $N>4\pi Q$, imposing the [digit test](anchor-digits.md#3-a-test-independent-of-the-exponent) at each repeated prime.

The previous test for $v>0$ excluded $u^2\equiv\pm1$. We recover **every collision under inversion modulo the whole odd part**. Inversion on a smaller quotient is a separate question. There is no claimed effective threshold.

**Idea.** In the collision, adding the two projected intervals can erase the reference entirely. We keep a second equation by testing the original positions before projecting. A possible two-position discrepancy between the two prefixes contributes exactly the correction needed to restore an autocorrelation. This allows one further step in the cyclic group algebra.

![Two positions swapped by a square root of minus one](even-collision.svg)

## 1. Keep one input upstairs

Assume a missing witness. We need only the remaining case $v\ge1$, $u^2\equiv-1\bmod t$. Use the sign difference $f_K+f_R$ on pairs modulo $m$, where $R=\lfloor m/d\rfloor$ for $d=3$ or 6 as in [the earlier argument](wrong-anchors.md#1-one-moving-boundary-at-any-wrong-reference). Here $f_i$ indicates the pairs of absolute magnitude at most $i$. At modulus $t$ put
$$
 I=\min(K\bmod t,t-1-(K\bmod t)),\quad J=\lfloor K/u\rfloor,\quad s=\lfloor t/d\rfloor .
$$
For $R$ the corresponding two lengths are both $s$. In the binary group ring of $G=\mathbb F_t^\times/\{\pm1\}$ write $U$ for the basis element at $u$, so multiplication by $U$ sends $f(x)$ to $f(x/u)$. Star inverts group elements. Set
$$
 S=f_s,\qquad E=f_J+S,\qquad D=f_I+f_J,\qquad
 Y=D+(1+U)E .
$$
This is the projected sign word. By [the arithmetic comparison](anchored-powers.md#1-from-a-missing-witness-to-equal-sets), $YY^*=0$ and $Y$ is orthogonal to every real unit signature, including translates. Its weight is therefore even by the self-overlap. Thus $YS^*=0$, since $S$ is a unit signature up to complement.

Write $[a]_t$ for the least nonnegative residue. For $c\ne0,u\bmod t$ and $L=K,R$ let
$$
 C_L(c)=\#\{1\le x\le L:(x,m)=1,\quad [x/c]_t\le x/u\}.
$$
Then $C_K(c)+C_R(c)$ has constant parity. Indeed take an even lift $w$ of $1/c$ modulo $t$ and test the sine unit at the odd multiplier $1-uw$ upstairs. Its sign at $x$ is
$$
 \lfloor(1-uw)x/m\rfloor=\lfloor-wx/t\rfloor+[[wx]_t\le x/u] .
$$
The first term sums to constant parity on the sign difference as $w$ varies. The difference for any two such $w$ is a lower unit signature since one may add the same odd multiple of $t$ to both even multipliers to make them odd, then divide the two sine units. The upper sine signs also have constant pairing, since the full weight is even for two distinct primes by [the permutation sign argument](crossings.md#1-the-two-sign-equations-we-need). Hence a possible complement has no effect.

Put $J_L=\lfloor L/u\rfloor$, $T_L=L\bmod t$ and $I_L=\min(T_L,t-1-T_L)$. At fixed $y=[x/c]_t\le J_L$ count $uy<x\le L$ with $x\equiv cy\bmod t$ and subtract multiples $x=uz$ with $y<z\le J_L$ and $z\equiv cy/u\bmod t$. No endpoint tie occurs at $uy$. The contribution modulo two, omitting terms independent of $c$, is
$$
 [[cy]_t\le T_L]+[[cy/u]_t\le J_L]+[[cy]_t<[uy]_t]+[[cy/u]_t<y].
$$
Add the same expression for $-c$, now assuming $c\ne\pm u$. The first two terms become $f_{I_L}(cy)+f_{J_L}(cy/u)$. The last two become $B_{c/u}(uy)+B_{c/u}(y)$, where $B_z(x)=[|zx|_t<|x|_t]$ in absolute magnitudes. Indeed a pair of opposite residues has odd count below a threshold exactly when the smaller lies below it and the larger above it.

Summing the last two terms for $K,R$ gives the pairing of $(1+U)E$ with $B_{c/u}$. This word need not be $Y$.

The pairing of $Y$ with $B_z$ is constant for $z\ne1$ on pairs. Indeed the ratio of two cosine differences $(c_1-c_z)/(c_1-c_{z'})$, where $c_i=\zeta_t^i+\zeta_t^{-i}$, is a real unit with signature $B_z+B_{z'}$. Its two factors from $1-\zeta_t^{1\pm z}$ divide the corresponding factors for $z'$ and conversely by geometric summation. Thus replacing $(1+U)E$ by $D$ costs only a constant. Writing $c=uz$, scaling by $u$ and combining the first two terms gives, for $z\ne1$ on pairs,
$$
 \big(UYE^*+(1+U)SE^*\big)(z)+
                 \sum_{y\in D} B_z(y)=\text{constant}.       \tag{1}
$$
Indeed the first two terms before scaling give $(f_I+U f_J)f_J^*+(1+U)SS^*$ at $c$. Use $YS^*=0$, $U^2=1$, and the fact that the coefficient of $ab^*$ at $c$ is $\sum_y a(cy)b(y)$.

## 2. Account for the discrepancy

The [cyclic inversion argument](smaller-anchor.md#2-obtaining-the-short-gap) yields $(1+U)Y=0$ since $U$ is the unique involution. In particular $(1+U)D=0$. We show below that $D$ is empty or consists of exactly two consecutive positions interchanged by $U$.

Set $C=0$ in the empty case, otherwise $C=\delta_i$ where those positions are $i,i+1$. In both cases $D=(1+U)C$. For $z\ne1$,
$$
               \sum_{y\in D} B_z(y)=
           \big((1+U)(C^* f_J+C^* C)\big)(z).
$$
For two positions, first use the common threshold $i-1$ at both. This gives $(1+U)C^*f_{i-1}$. At $i+1$ one more hit is possible, namely the image $i$, which occurs exactly at $z=U$. This is the second term off the identity. Also $J=i-1$ or $i+1$, and changing the threshold between them costs zero because $(1+U)D=0$.

Now put $V=E+C$, so $Y=(1+U)V$ and $UY=Y$. Substitution into (1) gives
$$
               (1+U)(V V^*+S V^*)=\text{constant}
$$
off the identity. The second term vanishes by $SY^*=0$. The remaining word is invariant under $U$ so the same constant holds at the identity.

Write $L=2^v$. In characteristic two decompose the group ring by characters of the odd factor of order $e$, leaving the cyclic group of size $L$ with generator $T$. In each component $1+U=(T-1)^{L/2}$ and $(T-1)^L=0$. At every nontrivial odd character the constant word vanishes. Inversion on the odd part is a power of Frobenius, so $V,V^*$ have the same order of vanishing at one in each component. Thus $V$ has order at least $\lceil L/4\rceil$. At the trivial character, pair $Y$ with every translate of the sine signature of an odd primitive root. Its weight is odd by [Gauss's lemma](windows.md#1-what-a-missing-witness-would-imply), so its component here is invertible. Consequently $Y=0$ there and $V$ has order at least $L/2$.

Summing $V$ over the subgroup of order $k=\min(4,L)$ now gives zero. Indeed the geometric sum in $T^{L/k}$ is $(T-1)^{L-L/k}$. Hence $E$ summed over this subgroup is supported on at most $k$ positions.

## 3. Short intervals cannot hide under these rotations

We give the details for both interval assertions. For a subgroup of fixed order $k=2$ or 4 on opposite pairs choose representatives $b_1,\ldots,b_k$. Every ratio $b_i/b_j$ for $i\ne j$ avoids every fixed rational up to sign for sufficiently large $t$. Otherwise raising to the power $2k$ gives a fixed nonzero integer divisible by arbitrarily large primes, unless the rational is $\pm1$, already impossible.

First suppose the sum over these rotations of an interval of magnitudes $(a,b]$ has bounded support. As $t$ tends to infinity pass to a subsequence with $a/t,b/t$ convergent. Then the limiting endpoints coincide or are 0 and $1/2$. To verify this, take all residues $x$ and the joint distribution of $(b_i x/t)_i$ modulo one. Pass to a subsequence on which each integral relation among the $b_i$ holds modulo $t$ eventually or fails eventually. The eventual relations form a saturated lattice since $t$ runs through increasing primes. By the character criterion the distributions tend to Haar measure on the connected subtorus they define. Explicitly, extend a basis of the saturated lattice to an integral basis and use geometric summation in those coordinates. Each original coordinate on this torus is a nonzero integer linear form, and no two are proportional by the ratio observation. Each has uniform marginal, so endpoint ties have measure zero. If there were a genuine interior endpoint, a jump hyperplane of the first form would have an open piece away from all jumps of the other forms by nonproportionality. The parity would change across this piece, contradicting its almost everywhere vanishing.

Second, for length $w=b-a=o(t)$ tending to infinity, any nonidentity ratio between the rotations gives $o(w)$ simultaneous hits. Otherwise at least $c w$ positions of the first interval would map to one of the two signed target intervals for some fixed $c>0$. Two such positions have difference $j\le2/c$ and their images have signed difference $z$ with $0<|z|\le w$. Pass to fixed $j$. Necessarily $|z|\to\infty$ by the ratio observation. Split the source into progressions of step $j$. Along each progression the image advances by $z$ modulo $t$, so the number landing in the target is
$$
 O((1+w|z|/t)(1+w/|z|))=o(w)
$$
by counting traversed periods and positions in each. This is a contradiction. Thus a sum of these rotated intervals cannot have bounded support for such $w$, since all but $o(w)$ positions in the first copy avoid the others.

Apply these facts first to $D$ with $k=2$. A limiting full interval would force $J/t\to0$ or $1/2$. Its complement is the union of two end pieces. If their total length grows, the same intersection estimate applies to the union, using the total length as upper bound for each piece. Its parity sum is the same since $k$ is even. Thus this total length stays bounded, forcing $K$ within $O(u)$ of zero or $m/2$, impossible by [the endpoint exclusions](wrong-anchors.md#1-one-moving-boundary-at-any-wrong-reference) with exponent $\eta/2$. Hence $D$ has bounded length. Three consecutive positions in it would have two images of the same sign, making $u$ a ratio of bounded integers, again impossible. A singleton cannot be invariant under the involution. This proves the claim in §2.

Finally apply the same facts to $E$ summed over the $k$ rotations there. Its reference endpoint tends to $1/d$, so only bounded length is possible. Thus $J=s+O(1)$ and $|K-R|=O(u)$. By [the short gap argument](smaller-anchor.md#1-why-a-short-gap-at-the-radical-suffices) with exponent $\eta/2$ this forces $K=R$. The [digit and angle arguments](wrong-anchors.md#3-count-transitions-instead-of-classifying-the-intervals) finish as before.

The [audit](audit_even_collision.py) checks exact crossing and correction identities independently of the asymptotic argument. No full formalization or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.

[EvenCollision.lean](EvenCollision.lean) verifies the signed comparison, involution and completed-square identities assuming the displayed relations. For a finite example the positions 8 and 9 modulo 29 are interchanged by 17 up to sign. Only the larger position contributes to the downward comparison at 17.
