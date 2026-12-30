# Forcing the first square ratio through a smaller field

**Proof draft and finite certificates, awaiting independent review.** The sign and binary digit tests leave open the possibility of a nontrivial everywhere unramified character. The point here is to use the tests again. They force a period on such a character. At a rational prime splitting in the real cyclotomic field, periodicity severely restricts the Lucas parameter. If only the obvious reductions survive, the character vanishes on every prime there. We can check generation of the class group modulo squares in a field as small as a cubic field.

![At conductor 277 a six-step period leads to a cubic field and one splitting test.](annihilator.svg)

## 1. The claim

Use [the Lucas conventions](two-masks.md#4-implications-for-lucas-sequences). Let $p\ge17$ be prime, $d=(p-1)/2$, $K=\mathbb Q(\zeta_p)^+$, $\eta_j=\zeta_p^j+\zeta_p^{-j}$ and $G=\operatorname{Gal}(K/\mathbb Q)$. Write $\sigma_j$ for the automorphism taking $\eta_i$ to $\eta_{ij}$. Let $P,Q$ be nonzero coprime integers with distinct characteristic roots of nontorsion ratio. Exclude $Q\equiv2\bmod4$. At $p,2p$ respectively put $s=1,-1$ and take
$$
 z=s(P^2/Q-2),\quad
 V_i=\frac{sQ(z-\eta_i)}{1+c\eta_i},
 \qquad c=\begin{cases}
 0& PQ\text{ even},\\
 \pm1,\ c\equiv sQ\bmod4& PQ\text{ odd}.
 \end{cases}
$$
A failure means no prime outside $P^2-4Q$ first divides the Lucas sequence at that index to odd order.

Take an odd positive primitive root $a\bmod p$, put $g=\sigma_a$, and write
$$
 u=\zeta_p^{(1-a)/2}\frac{1-\zeta_p^a}{1-\zeta_p},\qquad
 L(v)=\frac{\sigma_2 v-v^2}{2v^2}\bmod2.
$$
In $A=\mathbb F_2[G]=\mathbb F_2[X]/(X^d-1)$ identify $g$ with $X$. Form the matrix over $\mathbb F_2$ whose column at $\sigma$ records the real sign bits of $\sigma^{-1}u$ (negative is one) and the coordinates of $L(\sigma^{-1}u)$. Write $R$ for its row space in $A$, an ideal by equivariance. The rows used here are ordinary vectors with coordinates indexed by $G$, interpreted as group-ring coefficients. Let $h$ be the least positive integer with $g^h-1\in R$, allowing $h=1$ if $R=A$. Write $h=2^b m$ with $m$ odd, $E=K^{\langle g^m\rangle}$.

**Theorem.** At failure, $V_j/V_1$ is square in $K$ whenever $\sigma_j\in\langle g^h\rangle$. To get every ratio it suffices to find a finite list of odd primes $\ell\equiv\pm1\bmod p$ with the two properties below.

1. For each $\ell$, reduce the $\eta_j$ at one place above $\ell$. For $w\in\mathbb P^1(\mathbb F_\ell)$ consider the quadratic residue signs of
$$
            \frac{w-\eta_j}{1+c\eta_j},\qquad \sigma_j\in\langle g^h\rangle,
$$
ignoring zeros and using numerator one at infinity. Only $w=2,-2,\infty$ for $c=0$, or $w=-c$ otherwise, can give constant signs.
2. The primes of $E$ above the list generate $\operatorname{Cl}(E)/2$.

If $m=1$ the empty list suffices. This is a criterion for arbitrary primes. It is not known here whether suitable lists always exist. The [certificate script](audit_annihilator.py) proves the conclusion for all three twists at the following conductors with deficient joint rank.

| $h$ | $p$ |
|---|---|
| 3 | 163, 547, 607, 853, 937, 1009, 1399, 1699, 1879, 1951, 2131, 2311, 2689, 2803 |
| 6 | 277, 349, 397, 709, 1777, 1789, 2797 |

Among the 424 primes from 17 through 2999, the row ideal is full at 398. The 21 certificates bring the ratio conclusion to 419. The five cases left by this check are 491, 827, 941, 2161 and 2927. The [five additional certificates](ratio-last.md) bring the total to 424 of 424.

This supplies the arithmetic hypothesis in the earlier [shallow infinity](shallow.md), [minus-one](paired.md) and [plus-one](cycle.md) tests. It gives no witness conclusion at centers or residue classes those tests leave untreated.

## 2. A simultaneous annihilator including even degree

Let $C=\operatorname{Cl}(K)/2$ and $H/K$ its elementary abelian class field, split at infinity. We claim $RC=0$.

First $g-1$ is invertible even on the space of quadratic characters unramified at all finite places, allowing ramification at infinity. A nonzero fixed character would give a quadratic extension of $K$ central over a cyclic quotient, hence abelian over $\mathbb Q$. Inertia at $p$ has order $d$ and the fixed field of inertia is quadratic unramified at every finite prime, impossible by Minkowski. The character space is finite by the narrow class field theorem, so injectivity suffices. This applies also to the ordinary subspace and by duality to $C$.

Put $F=K(i,\zeta_p)$, $T=HF(\sqrt{\sigma u}:\sigma\in G)$. We have $H\cap F=K$. Indeed among the three quadratic subfields of $F/K$ the only totally real one is $K(\sqrt{4-\eta_1^2})$, ramified at $p$ since $2-\eta_1$ has valuation one and $2+\eta_1$ is a unit. Given any $x\in C$, choose $\rho\in\operatorname{Gal}(T/K)$ fixing $F$ and acting by $x$ on $H$. For a unit $v$ whose square root lies in $T$ write $b_\rho(v)$ for the sign bit on that root. Then
$$
              \left(\sum_{\sigma\in G} b_\rho(\sigma^{-1}u)\sigma\right)x=0. \tag{1}
$$

Indeed Chebotarev over $K$ realizes $\rho$ at a degree-one prime $\mathfrak q$ above $l\nmid2pa$ since $T/K$ is abelian and higher residue degrees have density zero. Then $l\equiv1\bmod4p$ and $[\mathfrak q]=x$. Apply [the auxiliary-unit calculation](missing-characters.md#2-the-auxiliary-unit) with $q$ there replaced by $p$. For clarity, the norm-one unit in $K(\sqrt l)$ is the product over nonzero squares $t\bmod l$ of $E_a(\zeta_p\zeta_l^t)$, where $E_a(Z)=Z^{(1-a)/2}(1-Z^a)/(1-Z)$. Neither its descent nor the norm calculation needs odd $d$. Writing the product as $\beta/\tau\beta$ by Hilbert 90, the norm of the invariant ideal $(\beta)$ has even valuations away from $l$. At $\sigma\mathfrak q$ the parity is the residue bit of $u$, since the product reduces to $u^{(l-1)/2}$ and $\tau$ negates the uniformizer $\sqrt l$. This bit is $b_\rho(\sigma^{-1}u)$. Principality proves (1).

Vary $\rho$ by any element fixing $HF$ and subtract the two equations. Since $x$ was arbitrary, the resulting row kills $C$.

* Products of two real conjugations fix $HF$ and give differences of sign rows.
* At places over two take the product of the local reciprocity images of units $1+2t$. This fixes $H$ and $K(\zeta_p)$ by unramifiedness. In $B=\mathcal O_K/2$ let $w=\bar t^2$ across the completions. By [the local Hilbert formula](one-unit.md#2-the-forced-zero) the bit on $\sqrt v$ equals $\operatorname{Tr}_{B/\mathbb F_2}(w L(v))$. In particular it fixes $i$ when $\operatorname{Tr}w=0$ since $L(-1)=1$. Every such $w$ is available as squaring is bijective.

Thus for every row $r$, $(g-1)r$ kills $C$. For a digit row use the nondegenerate trace pairing on the finite étale algebra $B$ to express the coordinate as a trace, then subtract its translate to make the weight trace zero. Invertibility of $g-1$ proves the claim.


## 3. How partial square ratios force complete splitting

Let $\pi_j=2-\eta_j$. At failure the [norm and digit argument](half.md#the-field-and-the-initial-test) gives $V_1$ even valuations away from $p$ and constant digit. Write $e\in\{0,1\}$ for the remaining parity. Choose $\epsilon=\pm1$ making
$$
                  U=\epsilon V_1/\pi_1^e
$$
a square modulo four. This works since $-\pi_1\equiv2+\eta_1=\eta_{1/2}^2\bmod4$. Thus the character $\chi$ of $\sqrt U$ is unramified at every finite prime by even valuation and the dyadic square congruence.

By [the two masks](two-masks.md#4-implications-for-lucas-sequences) and [the shifted tests](prime-signs.md) the signs of $V_1$ agree. Hence $U$ has constant sign. In fact it is positive. The sign map on finite-unramified square classes is equivariant and its image contains no nonzero invariant vector. Indeed $g-1$ acts surjectively on the source by §2 and so on its finite-dimensional image. This proves positivity and puts $\chi$ in the ordinary character group $C^\vee$.

The annihilator gives $(g^h-1)C=0$, so $g^h$ fixes $\chi$ by duality. Equivalently $\sigma_j U/U$ is square for every $\sigma_j\in\langle g^h\rangle$. This gives the asserted ratios since $\pi_j/\pi_1$ is the square of a real sine quotient.

Apply property 1. Each tested expression has the same quadratic character when nonzero, because it is the reduction of $V_j$ divided by a common scalar. When $\ell\mid Q$ take infinity and scalar $P^2$ instead. Thus $z$ reduces to a listed value. For these values the ratios across **all** indices reduce to nonzero squares. At $2$ use $\pi_j/\pi_1$, at $-2$ use $2+\eta_j=\eta_{j/2}^2$, and the other listed cases give constants. No numerator vanishes since the reduced root of unity still has order $p>3$. Therefore all primes above $\ell$ have the same bit for $\chi$. They all have bit zero. Indeed evaluation at the full set of these primes is again an equivariant map on $C^\vee$ and its image has no nonzero invariant vector.

Suppose $\chi\ne0$. In the span of its translates every character still vanishes at the tested primes and $(g^m-1)^{2^b}=g^h-1$ kills the span. Taking a last nonzero iterate gives a nonzero character fixed by $g^m$. The quadratic extension it defines is abelian over $E$ by the same central argument as in §2. Inertia above $p$ has order $[K:E]$ and is the only possible finite inertia. Its fixed field is a quadratic extension of $E$, unramified everywhere and split at the tested primes, since these already split completely in $K/E$. This contradicts property 2 by ordinary class field theory.

**A coefficient consequence without any rank hypothesis.** At the shallow plus-one center $z\equiv5\bmod8$ for odd coefficients, the necessary conditions in [the coefficient table](cycle.md#5-the-coefficient-constraint-removes-five-more-residues) hold under failure alone. Indeed the signs of $B_i=(z-\eta_i)/(1-\eta_i)$ agree by the shifted tests. Use the table's $U_i=-V_i/(-\pi_i)^e$, positive by the argument above. The place above $p$ splits because it is principal, so the same reduction modulo $\pi_i$ applies. For each integral dyadic expression $1+4w$ used there the rational norm is positive of even valuations, hence square. Reducing the norm modulo eight gives $1+4\operatorname{Tr}(w)\equiv1\bmod8$ by the determinant formula, exactly the global trace condition used in the table. Thus $s=1$ requires $p\mid P^2-4Q$ and $p\equiv1,5\bmod24$ and $s=-1$ requires $p\equiv1\bmod6$. No individual dyadic splitting claim is needed here.

## 4. Checking the certificates

Run `python3 audit_annihilator.py` with SymPy. For the row ideal it suffices to use the sign at the identity and the coefficient of $\eta_1$ in the digit, together with their cyclic shifts. The $\eta_j$ for $1\le j\le d$ form a basis modulo two, since the cyclotomic basis of the full field can be taken as the nonidentity powers of $\zeta_p$ and conjugation pairs them. In column $\sigma_j$, use the sign at $j^{-1}$ and the digit coefficient at $j$. Reducing the [digit identity](cycle.md#4-taking-the-digit-of-a-sum) gives $\eta_a L(u)=\sum_{i=1}^{a-1}\eta_i$. The code verifies this identity by multiplication. The polynomial gcd of the rows and $X^d-1$ generates $R$, including repeated factors.

For the split test the code finds $x$ in the prime field with $T_p(x)=2$, $x\ne2$, where $T_0=2,T_1=x,T_{j+1}=xT_j-T_{j-1}$. If $x=t+t^{-1}$ then $t$ has order $p$, giving one reduction of the traces. Only one reduction is needed. All parameter residues including infinity are tested.

In the examples $m=3$. Let $C_i$ be the three cosets of cubes in $\mathbb F_p^\times$ in cyclic order and $\theta_i=\sum_{j\in C_i}\zeta_p^j$. These are an integral basis of $E$, by taking invariants on the permuted cyclotomic basis above. Their multiplication table follows by counting sums of exponents and using $\sum_i\theta_i=-1$. Its discriminant is $p^2$ by total tame ramification at $p$ and no other finite ramification. Minkowski bounds ideal class representatives by $2p/9$. It suffices to generate using the primes above split rational primes up to that bound since inert prime ideals are principal. Splitting means cubic residuosity modulo $p$.

The script includes these split primes and the tested $\ell$. Above each rational prime $r$ the three ideals are recorded by residue triples of the periods, ordered cyclically. It verifies the multiplication table, so each triple gives a distinct surjection onto $\mathbb F_r$. Each rational prime contributes the relation summing its three ideals. For a small integral combination of $1,\theta_0,\theta_1$ take its absolute norm by a determinant. For each ideal where it reduces to zero divide the norm by $r$ once. Use a relation only if the remainder is one. This certifies the complete principal factorization using distinct ideals. Rotate the relation simultaneously in all triples by Galois conjugacy. Finally kill the three ideals over $\ell$. Full binary row rank proves property 2. No class-number tables, class-number conjectures or prime-generation heuristics enter this calculation.


## 5. A uniform substitute for the residue enumeration

One can use a short relation in the row ideal even when the period $h$ is large. Write $R^*$ for the image of $R$ under $\sigma\mapsto\sigma^{-1}$ and $k=d-\dim R$. Choose a nonempty set $S\subseteq\{1,\dots,d\}$ such that $\sum_{j\in S}\sigma_j\in R^*$. If $k<d$, some such set is contained in $\{1,\dots,k+1\}$ by linear dependence modulo $R^*$.

**Variant.** In the theorem one may replace property 1 at any given prime $\ell$ by the following numerical condition. Write $\ell=lp+\delta$ with $\delta=\pm1$. Require
$$
 \ell-3-2l(1+2|S|)>4l\sqrt\ell\sum_{j\in S}j .
$$
Different primes can use different relations. For instance at $p=2311$ the relation $S=\{1,2,3\}$ works for $\ell=4621$ by this bound. Indeed $h=3$ and $1,2,3$ represent the three distinct cosets modulo cubes. Thus the product operator acts on the character as $1+g+g^2$, which vanishes since $g-1$ is invertible. This reasoning requires only that the operator kills the character, as is also true for any member of $R^*$.

Indeed $\prod_{j\in S}\sigma_j U$ is square by §2 and duality. Suppose $z$ reduces to $w$ outside the listed special values. Over $\mathbb F_\ell$ take the torus $T$ with rational points $\mathbb F_\ell^\times$ if $\delta=1$, or the norm-one elements in $\mathbb F_{\ell^2}^\times$ otherwise. The latter is the affine conic $x^2-Dy^2=1$ with $D$ nonsquare. Both compactify to a projective line, missing at most two rational points. Use a multiplicative coordinate $t$ over the algebraic closure, $x+y\sqrt D$ in the conic case. Set $Y_j=t^j+t^{-j}$ and form the reduction
$$
 F(t)=\prod_{j\in S}
 \frac{\epsilon(P^2-2Q-sQY_j)}{(1+cY_j)(2-Y_j)^e}.
$$
This is defined over $\mathbb F_\ell$ since $Y_j$ is invariant under inversion. The power map $t\mapsto t^l$ sends $T(\mathbb F_\ell)$ onto the $p$th roots of unity with fibers of size $l$. Except for image 1 and at most $2|S|$ other image points where a numerator vanishes, $F(t^l)$ takes nonzero square values there by reduction at the indicated embedding.

To see that $F(t^l)$ is geometrically nonsquare, consider the equations $u+u^{-1}=w$ when finite and $u+u^{-1}=-c$ when $c\ne0$. At least one has roots of order above two by the excluded special values. If both do, the larger order $N$ is unique. Indeed the second order is three or six, and in each of these orders all primitive roots have the same trace, which would force $w=-c$ in case of equality. Put $J=\max S$. Choose $t$ of order $JN$ with $t^J$ equal to a root of order $N$. Such a lift exists by surjectivity on primitive roots, since $\ell>J$. At smaller indices the order of $t^j$ is strictly larger than $N$. Hence this is a simple zero or pole, unaffected by the factors $2-Y_j$. Pullback by the $l$th power remains unramified there.

The smooth projective model of $y^2=F(t^l)$ thus has at most $4l\sum j+2$ geometric branch points. Each numerator and twist contributes at most $2lj$, the factors $2-Y_j$ have only even zeros on the torus, and the two boundary points account for the remaining allowance. Riemann–Hurwitz gives genus at most $2l\sum j$. The count of split points gives at least $2(\ell+1-2-l(1+2|S|))$ rational points upstairs, contradicting Hasse–Weil under the inequality. This forces a listed reduction, as needed in §3. The numerical test alone does not ensure generation of the class group.


The general theorem is a paper argument and the certificate batch is computational. Neither is Lean verified. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, exposition and verification.
