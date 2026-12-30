# Why the correction cannot vanish

The [grid reduction](grid-lean.md) leaves a possible ambiguity at the empty and full sign prefixes. We now have a Lean proof that the [arithmetic correction](spacing-lean.md) cannot equal either of their paired vectors at any odd conductor with two distinct prime factors. The main step is elementary. A difference of neighboring folded signs detects one divisibility condition.

## The precise statement

Let $N$ be odd and $q\ge5$ a prime dividing $N$. Let $M$ be **any divisor of $N/q$**. Put $W_h(x)=|x|_h\bmod2$, using the magnitude of the least absolute residue modulo $h$. Form

$$
 D_N(a)=\sum_{\substack{h\mid N,\ h>1,\ (h,a)=1\\ N/h\,\text{squarefree}}}
 W_h(a^{-1}).
$$

**Theorem.** For some $0<a<a+M<N$, the bits $D_N(a)$ and $D_N(a+M)$ differ. This includes prime and prime-power conductors. There is no upper bound on $N$ and no requirement that $q$ be largest.

For the application, $M$ is $N$ with its entire largest-prime power removed. On mixed conductors the largest prime is at least five. Both extreme sign vectors are zero by the full-prefix identity, so neither can equal the paired correction. The distinction matters at prime powers, where the theorem about $D_N$ still holds but this proof of the full-prefix identity does not apply.

## The common reduction

Suppose all the pairs agreed. Stepping along each arithmetic progression in $1,\ldots,N-1$ makes the correction equal at any two arguments congruent modulo $M$. We will use only positive representatives below $N$.

Write $m$ for the product of the distinct primes in $N$, $L=N/m$, $R=\gcd(m,L)$ and $S=m/R$. Thus $N=LRS$. The integer $R$ contains the primes that repeat, once each. The integer $S$ contains those that occur just once. Among divisors $h$ of $N$, the squarefree-quotient condition is exactly $L\mid h$.

Factor $N=AB$ with $(A,B)=1$ and $A>1$. For any $z$ coprime to $A$ take $x$ inverse to $z$ modulo $A$ and zero modulo $B$ by the Chinese remainder theorem. This forces $0<x<N$ for the least nonnegative representative. Now $h$ is coprime to $x$ exactly when $h\mid A$, for $h\mid N$. Therefore

$$
 D_N(x)=\sum_{L\mid h,\ h\mid A} W_h(z).
$$

The harmless term at $h=1$ is zero. This calculation allows different splittings $A,B$ at different arguments.

## When the distinguished prime repeats

Suppose $q\mid R$. Take $A=LR$, $B=S$ and $z_i=1+Li$. Every such $z_i$ is coprime to $A$, since $R\mid L$. Let $G(i)$ be the correction at the corresponding $x_i$. The surviving moduli are $Lv$ with $v\mid R$. For a least signed representative $w$ of $i$ modulo $v$, the integer $1+Lw$ is still in the least signed interval modulo $Lv$ since $L\ge3$. Thus

$$
 G(i)=\sum_{v\mid R}(1+W_v(i)).
$$

Moving one step changes parity except at the wrap from $(v-1)/2$ to $-(v-1)/2$. Consequently

$$
 G(i+1)+G(i)=\sum_{v\mid R}\big(1+[v\mid 2i+1]\big).
$$

Choose $t$ zero modulo $R/q$ and equal to $(q-1)/2$ modulo $q$. This is possible since $R$ is squarefree. At $i=0$ the divisibility indicator holds only at $v=1$. At $i=t$ it holds exactly at $1,q$. The two differences therefore disagree.

Yet $z_t$ and $z_0$ agree modulo $LR/q$, as do $z_{t+1}$ and $z_1$. Their respective inverses agree there too, and the corresponding $x$ values agree modulo $S$. Thus $x_t,x_0$ agree modulo $N/q$, and likewise $x_{t+1},x_1$. This contradicts the assumed equality of the correction along each progression.

For example take $N=225$, $q=5$, $M=9$. Then $L=R=15$ and $t=12$ works.

| $i$ | $1+Li$ | $x_i$ | $x_i\bmod9$ | $D_N(x_i)$ |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 0 |
| 1 | 16 | 211 | 4 | 1 |
| 12 | 181 | 46 | 1 | 1 |
| 13 | 196 | 31 | 4 | 1 |

The discrepancy occurs between 1 and 46. At least one adjacent step of nine between them must change the bit.

## When the distinguished prime occurs once

If $L=1$, take $A=q$ and use $z=1,2$. Only $h=q$ contributes. The two folded bits differ since $q\ge5$, and both arguments are multiples of $N/q$.

Otherwise take $z=1+Lq$, first with $A=LRq$ and then with $A=LR$. Both arguments are zero modulo $S/q$ and inverse to $z$ modulo $LR$, so they agree modulo $N/q$. Only the terms containing $q$ distinguish the sums. At $h=Lq$ the residue is one. Every other such $h$ is at least $3Lq$, so the even integer $1+Lq$ is already a least absolute representative. This gives exactly one discrepancy.

## Formal scope and replay

* [CorrectionCRT.lean](CorrectionCRT.lean) proves the restriction of the divisor sum and the progression argument. [CorrectionCompare.lean](CorrectionCompare.lean) compares different splittings.
* [CorrectionShift.lean](CorrectionShift.lean) proves the adjacent-step identity and the single changed divisor. [CorrectionSingle.lean](CorrectionSingle.lean) handles the cases where $q$ occurs once.
* [CorrectionNonzero.lean](CorrectionNonzero.lean) assembles the cases from the prime factors of $N$. Its theorem `nonzeroD` accepts any correct modular-inverse function.
* [CorrectionEndpoint.lean](CorrectionEndpoint.lean) proves existence of such a function. Theorems `nonzeroTarget` and `noExtreme` give the resulting statements without an inverse-function hypothesis. The theorem `exclusionFromGrid` combines these facts with the grid induction at mixed conductors having a repeated prime. It still assumes the squarefree base and one-prime grid tests. The passage from Lucas sequences to these sign equations remains a separate arithmetic step.

Run `bash verify_correction.sh` from this directory. The script uses the Lean project in `../../lean` unless `LUCAS_LEAN_DIR` is set. If Lean and compiled mathlib are already on the paths, use `LUCAS_PREBUILT=1`. [CorrectionChecks.lean](CorrectionChecks.lean) checks 19 declarations. Lean 4.24.0 reported only `propext`, `Classical.choice` and `Quot.sound`.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments, formalization, verification and exposition.
