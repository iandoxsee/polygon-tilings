# Extending the comparison past one third

**Follow-up.** The [one-third](thirds.md) and [one-sixth](sixths.md) arguments close the remaining angle ranges. See [the digit argument](lifted-digits.md) and [the resulting linear bound](linear.md).

Draft for independent review. Ian Doxsee used Astra 6.3 extensively. This note supplements the [dyadic prefix argument](dyadic.md) at $N=q^e$, $q\ge5$ prime. It is a paper argument, with no Lean verification claimed.

Let $h=(q-1)/2$, $s=\lfloor q/3\rfloor$, $t=\lfloor q/6\rfloor$. Fold each cutoff as in that argument to $[0,h]$. With odd $PQ$ the reference cutoff folds to $s$ or $t$ respectively, because $q^{e-1}\equiv\pm1\pmod6$. Write $k$ for the folded variable cutoff.

For odd $m$ prime to $q$ use
$$
 F_m(r,j)=\lfloor mrj/q\rfloor-\lfloor rj/q\rfloor\pmod2.
$$
The negative sign of the cyclotomic unit $E_m$ at the embedding indexed by $rj$ has precisely this bit. At failure, the sum over the interval strictly above the lesser cutoff through the greater is constant in $r\in\mathbb F_q^\times$ for each such $m$. Indeed translations preserve the full sum, and each translate has the same reduction $m$ above $q$. Equivalently use [the comparison](angle-lock.md#1-what-is-being-measured) with the translated $S_m$. Testing at $m=3$ already gives equality of the two cutoffs if $k\le s$.

## Reference at one third

**Claim.** Failure requires $k=s$ or $k>4q/9$.

Suppose $s<k\le 4q/9$. The $m=3$ bit on $(s,k]$ is identically one at $r=1$ and identically zero at $r=1/2\pmod q$. For the second assertion, halving each $j/q$ on the circle lands in $(1/6,1/4)$ or $(2/3,3/4)$. Thus the gap $k-s$ must be even. Let $d$ be the exact power of two dividing it.

The reason to use $m=9$ next is that $\lfloor9j/q\rfloor=3$ throughout the gap. At $r=(1+cq)/d$ we get
$$
 F_9(r,j)=\lfloor(9cj+3)/d\rfloor-\lfloor cj/d\rfloor\pmod2.
$$
The omitted perturbations are less than $1/d$. This word has period $d$. In one full period $cj$ runs through all residues. The sum of $\lfloor(9u+3)/d\rfloor$ over $0\le u<d$ equals $4(d-1)+3$, since $9u+3$ also runs through all residues modulo $d$. The period has odd weight. The gap consists of an odd number of periods, whereas at multiplier one its total bit is zero by even length. This is the desired contradiction.

More generally, on any interval of even length where $\lfloor mj/q\rfloor=A$ is fixed, the same argument works if $(m-1)/2+A$ is odd. The period sum is $(m-1)(d-1)/2+A$. On the last interval abutting $q/2$ this parity is always even, explaining the limitation of the argument.

## Reference at one sixth

If $k>s$, failure requires $h-k$ even and $t\equiv0,3\pmod4$. Thus $k=t$ is forced for all $q\equiv7,11,13,17\pmod{24}$.

To see this, multiply the positions of the sum by two and discard a full set of opposite pairs. Put $L=h-k$. The positions left, with multiplicity taken modulo two, are
$$
 2,4,\ldots,2t \qquad\text{and}\qquad 1,3,\ldots,2L-1.
$$
Indeed the doubled upper tail is the second list after sign reversal. All are at most $s$, so their total $m=3$ bit is zero at multiplier one. At multiplier $1/2$ the bit on the lower third is the parity of the position, forcing $L$ even. At multiplier $1/4$ it detects positions $2\pmod4$ by the periodic formula in the [lower third](dyadic.md#lower-third), forcing $\lceil t/2\rceil$ even.

These are necessary conditions only. At $e=1$ and fixed complex roots the folded variable cutoff cannot equal its reference for sufficiently large $q$, since the angle is irrational in units of $\pi$. Thus the first claim settles those fixed angles with $\rho<4/9$ when the reference is one third. It does not cover all angles in both reference cases.

## When the variable cutoff is very near one half

A second test crosses the last interval for most prime classes. For $q>7$, $b=3$ or $6$ denoting reference $a=\lfloor q/b\rfloor$, **failure with $k>4q/9$ is possible only in at most 180 or 120 respectively of the 4608 unit classes modulo 20160**. In particular for $b=3$ and $q$ outside those 180 classes, every variable cutoff different from the reference is ruled out, with no restriction on the angle.

Use the actual orthogonality statement of [the comparison](angle-lock.md#1-what-is-being-measured). Up to a fixed bit $E$ times the full set, the interval $(a,k]$ is orthogonal to every $S_r$. For $1\le u\le9$, subtract $S_{q+2}$ from $S_{q+2u}$ to obtain $\lfloor 2uj/q\rfloor\bmod2$ on $1\le j\le h$. Let
$$
 W(u,z)=\sum_{i=1}^{u-1}\max(0,z-\lfloor iq/(2u)\rfloor)\pmod2.
$$
Counting each threshold crossing gives exactly the sum of these bits through $z$. All thresholds lie at or below $4q/9$, so on the omitted tail the bit is $u-1\bmod2$. Writing $L=h-k$ yields a necessary test for one common bit $e=1+E$,
$$
 W(u,a)+L(u-1)\equiv e W(u,h)\pmod2\qquad (1\le u\le9).
$$
The first sector argument gives $L\equiv h-s$ for $b=3$, the second gives $L$ even and $t\equiv0,3\pmod4$ for $b=6$. Thus the tests involve $q$ alone. Each term depends only on $q\bmod20160$ since $4u$ and $24$ divide this modulus, and the sign of each floor difference is determined weakly by comparing its rational slopes. The [finite residue count](audit_crt.py) gives 180 and 120. This count uses an exact finite enumeration, separate from [the sample tests](audit_sectors.py) of the two sector arguments. Classes passing the test need not yield failures.

One can replace nine by any integer $2\le M<q$, when $k>(M-1)q/(2M)$. This supplies more tests at the expense of a narrower sector.

For the reference at one sixth the cutoff range between $q/3$ and $4q/9$ is still relevant. The same finite count for shorter tests gives these bounds.

| $M$ | Assumed $k/q$ greater than | Classes remaining out of 4608 for $b=6$ |
|---|---|---|
| 3 | $1/3$ | 2304 |
| 4 | $3/8$ | 1152 |
| 5 | $2/5$ | 864 |
| 6 | $5/12$ | 864 |
| 7 | $3/7$ | 576 |
| 8 | $7/16$ | 288 |
| 9 | $4/9$ | 120 |

## Consequences at primes and twice primes

Write $x=\arccos(|P|/(2\sqrt Q))/\pi$. Combining these arguments with [the first-prefix theorem](dyadic.md) gives the following paper conclusions for fixed coprime nonzero complex-root coefficients of nontorsion root ratio.

* **For all sufficiently large primes $q$, at least one of $q,2q$ has a witness.** In fact a fixed choice works for the sequence. Take $q$ if $x<1/4$ and $2q$ otherwise.
* **Both indices** have witnesses for all sufficiently large primes in each row below.

| Coefficients | Sufficient range of $x$ for both |
|---|---|
| $PQ$ even | $0<x<1/2$ |
| $P,Q$ odd, $Q\equiv1\pmod4$ | $1/6<x<4/9$ |
| $P,Q$ odd, $Q\equiv3\pmod4$ | $1/18<x<1/3$ |

![Sufficient angle ranges for both indices](sectors.svg)

Indeed $\rho=x$ at $q$ and $1/2-x$ at $2q$. The [reference](angle-lock.md#1-what-is-being-measured) for odd coefficients has angle fraction $1/3$ if $s'Q\equiv1\pmod4$ and $1/6$ otherwise, with $s'=1$ at $q$ and $-1$ at $2q$. In the one-third case $\rho<4/9$ forces equality with the reference length at failure. In the one-sixth case $\rho<1/3$ does the same. Equality is impossible once $q>1/|\rho-\rho_0|$, since the two arguments of the floors are more than one apart. The denominator is nonzero by irrationality. These tests use no sign rank computation. The upper limits are sufficient only.

[Direct checks](audit_sectors.py) of the two contradictions use 30,784 and 35,246 cases, respectively. Run `python3 -B audit_sectors.py`. They concern the interval identities, with the arithmetic comparison as a separate input.
