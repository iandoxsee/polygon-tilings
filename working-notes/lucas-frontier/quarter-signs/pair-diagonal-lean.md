# The diagonal test from the integer Lucas recurrence

[Lean source](PairDiagonal.lean) · [Arithmetic setting](pair-detect.md)

Lean 4.24.0 with `import Std` checks the local obstruction for every positive exponent pair. It also checks the sign in the possible old-prime twist. For a concrete family it constructs a character from a seven-entry residue table. The file stops at excluding a specified form of the integer cyclotomic factor. Deducing the primitive-divisor statement uses the external arithmetic inputs below.

## What is proved

Write $U_0=0$, $U_1=1$, $U_{n+2}=P U_{n+1}-Q U_n$. A `Test` is an integer-valued function $\chi$ with prescribed values at zero and one, multiplicativity, nonzero values squaring to one, and $\chi(x+y)=\chi(y)$ if $\chi(x)=0$. A Legendre symbol extended by zero has these properties. Let $f(n)=\chi(U_n)$ and assume $\chi(Q)\ne0$.

The starting data are a zero $f(d)=0$ and odd multipliers $p\le q$ with $q\equiv\pm p\pmod d$. In both rows take $\chi(-1)=-1$.

| Checked reversal | Additional data |
|---|---|
| `oddRank` | $d$ odd and $d\mid p^2+1$ |
| `evenRank` | $d=2k$, $k$ even, $f(k)\ne0$, and $p^2=1+dm$ for some odd $m$ |

For either row, let $w=p^i q^j$ with $i,j\ge0$. The theorem `allPowers` gives $\chi(C)=-1$ for **every integer** $C$ satisfying
$$
      C\,U_{pw}U_{qw}=U_wU_{pqw}.                              \tag{1}
$$
For distinct primes $p,q$ the cyclotomic factor $C_{p^{i+1}q^{j+1}}$ satisfies (1) by Möbius inversion. Lean takes (1) as the input in place of constructing that polynomial.

**Strengthening.** Neither a first-occurrence computation nor primality of the multipliers is needed for this test. The odd case uses any zero at the specified odd index. The even case only adds the half-index check. The more general `nonsquare` works for *every odd stride* $w$ such that $f(w)\ne0$. In particular it simultaneously excludes a square for an entire family of sampled four-term quotients. At a general stride the quotient need not be an individual cyclotomic factor, and a primitive divisor at the top index does not follow from that exclusion alone.

## How the recurrence enters

* `add` and `det` prove addition and determinant identities by recurrence. In particular $U_{n+k}U_{k+1}-U_kU_{n+k+1}=Q^kU_n$.
* `shift`, `jump`, `cassini` and `qpow` derive $f(dm+n)=z^m f(n)$ and $z^2=\chi(Q)^d=1$ with $z=f(d+1)$.
* `reflect` uses the determinant when $n+k=dm$, $k$ odd. It gives $f(n)=\chi(Q)\chi(-1)z^m f(k)$. The proof works at nonnegative indices without extending the recurrence backwards.
* `atHalf` gives $z=\chi(-1)$ when $d=2k$, $k$ even and $f(k)\ne0$. This uses the determinant at $n=k$ and cancellation of a nonzero sign.
* `sameSign` finds a single sign $s$ such that $f(qw)=s f(pw)$ for all odd $w$. Applying this twice gives `diagonal`, the identity $\chi(C)=f(w)f(p^2 w)$ when $f(pw)\ne0$.
* Both reversal rows give $f(p^2w)=-f(w)$ at every odd $w$. The lemmas `survives` and `tower` prove the required nonvanishing. A zero at $pw$ would propagate to $p^2 w$, contradicting reversal at a nonzero starting value. The same-sign lemma transfers this to $qw$.

## Signed twists and the concrete family

The theorem `noSquare` excludes $C=y^2$. The stronger `noTwist` excludes
$$
 C=\sigma b^e y^2,\qquad \sigma,\epsilon\in\{1,-1\}
$$
under $\chi(C)=-1$, $m\nmid2$, $C\equiv y^2\equiv1\pmod m$, and either $e=0$ or $b\equiv\epsilon\pmod m$ with $\chi(\epsilon b)=1$. It derives $\sigma=\epsilon^e$ before testing the character. For the application take $m=p$, $b=q$ and $\epsilon=(\Delta/q)$.

The definition `seven` verifies all character laws for the table with positive classes $1,2,4$ modulo seven by finite computation and integer arithmetic. The theorem `eightFamily` establishes $\chi(C)=-1$ directly from (1) at $(P,Q)=(2,-9)$ or $(2,5)$ whenever $p,q\equiv\pm3\pmod8$, $p\le q$. It checks $f(8)=0$, $f(4)\ne0$ and the reversal congruence. No separate rank or character hypotheses remain in this example.

## Boundary and reproduction

The general Legendre character construction, cyclotomic factorization (1), structural reduction of a missing witness to a signed twist and the auxiliary-prime supply are outside this file. In particular the congruences used by `noTwist` still come from [the order argument](pair-detect.md#3-excluding-a-signed-twist). For real roots the independent [Return theorem](../sieve/return-rank.md) suffices after `noSquare`.

Run `lean PairDiagonal.lean` from this directory using Lean 4.24.0. The five `#print axioms` queries for `oddRank`, `evenRank`, `allPowers`, `noTwist` and `eightFamily` reported only `propext`, `Classical.choice` and `Quot.sound`. The file compiled without warnings.
