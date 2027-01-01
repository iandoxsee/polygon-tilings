# Adding a prime to an already fixed index

[Sign lemma and supply](antipodal.md) · [Checks](check_antipodal.py)

**Proof draft for review.** Fix one or finitely many eligible Lucas sequences with nonreal roots. Fix **any** odd integer $m>1$, any $c\ge0$, and any $e\ge1$. The factors of $m$ are already chosen and may include 3. For the index
$$
                           2^c m p^e
$$
inside **every** prescribed reduced progression for the new prime $p$, one can find a reduced subprogression giving a witness throughout, after deleting finitely many primes. The proof uses only local nonsquare tests at fixed auxiliary primes. A finite collection of those tests can certify a fraction as close to one as desired within the given progression. Both conclusions hold simultaneously for any finite list of triples $(m,c,e)$.

This is a statement about **how to certify** the result. The [one-moving-prime theorem](../sieve/moving-prime.md) already gives strong counting results including unrestricted exponents. The local construction here adapts to any already chosen primes, without a height or large-sieve input. It also gives an infinite inductive construction below.

## 1. Arrange the old prime factors

Let $s=\omega(m)$, $2^{u-1}>s$ with $u\ge2$. Use primes $d$ with

* $v_2(d-1)=u$,
* every $r\mid m$ prime a quadratic nonresidue modulo $d$,
* the odd part of $d-1$ coprime to $e(e-1)$ when $e>1$.

These conditions are compatible in a fixed progression by CRT and quadratic reciprocity since $d\equiv1\bmod4$. At $r\mid m$ impose a nonsquare, automatically different from 1. At other odd primes dividing $e(e-1)$, when $e>1$, exclude 0 and 1. Also fix $d$ modulo 3 to be 2 if not already specified. Take $d$ large and outside all the fixed moduli.

We may require an auxiliary prime $\ell\equiv3\bmod4$ of exact rank $2^c d$ as in [the supply proof §3](antipodal.md). That argument works also for $d\equiv5\bmod12$. For odd coefficients the sixth power of the companion matrix is 1 modulo four, so $U_d$ or $V_d/A$ with sampled odd $A$ has the fixed residue at 5, odd by the period modulo two. The other parity cases are unchanged. Both signs occur with positive relative frequency by the same Vinogradov argument. Thus the available $d$ have divergent reciprocal sum. For a fixed test problem different $d$ give different $\ell$, and none of the $\ell$ can be a $d$ by reduction modulo four.

## 2. Sum away the odd part

Use $f$ from [the sign lemma](antipodal.md) on units modulo $4d$ and put $w=m/\operatorname{rad}(m)$. Form
$$
              H(a)=\left(\prod_{r\mid m,\ r\ {\rm prime}}\delta_r\right) f(wa).
$$
Since at least one difference occurs, the ambiguity of adding $2d$ to the odd lift disappears. Changing the input lift changes each summand by the same constant bit. Thus $H$ is a function on $G=(\mathbb Z/d)^\times$.

Write $G=C\times J$ with $C$ cyclic of order $2^u$ and $J$ odd. For a word on $G$ use a bar to denote summation in bits over $J$. Take $f_0$ by using lifts equal to 1 modulo four. Write $z$ for a generator of $C$, $X=1+\tau_z$, $D=2^{u-1}$. Then
$$
                  X^D\overline f_0=1,\qquad X^{D+1}\overline f_0=0,
$$
since $|J|$ is odd and multiplication by $-1\bmod d$ in these lifts reverses the sign. In computing $\overline H$ we may use these lifts for all multipliers at a cost of an additive constant independent of the argument. Indeed changing the lift of a term at fixed input modulo four adds a bit depending only on its multiplier modulo four. Summation over $J$ commutes with translation and removes the odd components of the multipliers. Each old prime has an odd logarithm in $C$ by the nonresidue prescription, so each old difference starts with $X$ and $\overline H$ is a translate of
$$
                   (X^s+\text{higher powers})\overline f_0
$$
up to a constant. Therefore $X^{D-s}\overline H=1$. In particular $\overline H$ is nonconstant.

The new bit at $2^c m p^e$ is
$$
                         H(p^e)+H(p^{e-1}).
$$
If this vanished for all residues $p\bmod d$ then summing over $J$ would give $\overline H(b^e)=\overline H(b^{e-1})$ for every $b\in C$. Indeed both powers permute $J$ for $e>1$. For $e=1$ the original equality would simply make $H$ constant. Of two consecutive powers one is odd, hence invertible on $C$. The other contracts $C$ to 1 on iteration after composing with that inverse. This would force $\overline H$ constant, a contradiction.

## 3. From one residue to a prime set

For $p$ larger than every prime of $m$, the only possible returning prime is $p$. The signed twist test of [§6](antipodal.md) applies also with $3\mid m$, since there are at least two distinct odd primes in the index. Require $(p/\ell)=(\Delta/p)$, refining first to fix the right side. This costs exactly half the nonzero classes modulo $\ell$. Thus for each $d$ at least a fraction $1/(2(d-1))$ succeeds. The class where the bit is one can be found by finite search. The auxiliary prime itself can be found by factoring the indicated finite cyclotomic values until a suitable $d$ is reached.

The disjoint pairs of prime moduli give independent conditions in the limit over $p$ for any finite batch by CRT and the prime number theorem in fixed progressions. The product of the missed fractions tends to zero as the batch grows by divergence of the reciprocal sum. For finitely many tests use disjoint batches (earlier choices exclude only finitely many moduli) and the union bound. Alternatively choose one successful class per test and combine by CRT. These arguments work in each refinement fixing the discriminant symbols. No bound on the auxiliary moduli is asserted.

**Infinite construction.** Prescribe any sequence of positive finite exponent caps $E_i$, and nonnegative finite caps $B_i$. There are increasing primes $p_1,p_2,\ldots$ such that for each nonempty finite set $S$ with largest position $j$, every index
$$
           2^c\prod_{i\in S}p_i^{a_i},\qquad
           0\le c\le B_j,\qquad 1\le a_i\le E_i,
$$
has a witness for each of the given nonreal sequences. For singleton $S$ use the previously established [complex prime-power bound with powers of two](../sieve/mixed-binary.md) by keeping primes above all $13Q$. For larger $S$, choose $p_j$ by the simultaneous extension just proved, since there are finitely many old subsets and exponents at step $j$. Each new prime can lie in an arbitrary prescribed reduced progression, even one specified after seeing the previous primes. The caps can grow without bound. They are fixed at their respective stages. This construction gives no simultaneous assertion with all caps infinite and no positive-density assertion for the resulting infinite sequence.
