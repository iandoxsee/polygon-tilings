# Two digits suffice for prime powers

**Theorem under review.** Let $P,Q$ be coprime nonzero integers, $Q\equiv2\bmod4$ and $\Delta=P^2-4Q<0$. In the sequence

$$
 U_0=0,\qquad U_1=1,\qquad U_{n+2}=P U_{n+1}-Q U_n,
$$

call a prime a witness at $n$ if it divides $U_n$ to odd order, divides no earlier positive term and does not divide $\Delta$. For **every prime power $N\ge25$**, both $N$ and $2N$ have witnesses. The argument also covers $N=16$. The bound is sufficient. The [prime case](seven.md) supplies exponent one. We prove the remaining cases here.

**What changes with the exponent?** A missing witness would require one unknown cutoff $k$ to give many prescribed signs. At $N=p^a$ we can choose tests that see only the leading and trailing base-$p$ digits of $k$, with leading zeros allowed. Moving the cutoff by one complete block makes exactly the same change in every test. Comparing two tests removes that change. There is then no need to bound the exponent.

![At 11 cubed two cutoffs differing by eleven share the same first and last digits](digits.svg)

The [mixed-index argument](mixed-digits.md) uses the same cancellation with longer blocks. It gives a further proposed result at $3^c p^a$ and $2\cdot3^c p^a$ for all $c\ge1$, $a\ge2$ and primes $p\ge11$.

## 1. The sign equation

We take $N=p^a$ with $a\ge2$, and restrict to $N\ge16$. For odd $p$ we treat $n=N$ and $2N$ together. For $p=2$ take $n=N$ only, as doubling just gives the next power. All equalities of sign bits are modulo two.

Write $H_v(r)=[2(r^{-1}\bmod v)>v]$, with least nonnegative residues. Under failure there are a single $0\le k<N/2$ and a bit $e$ such that for every positive odd $r$ coprime to $p$,

$$
 \sum_{\substack{1\le j\le k\\p\nmid j}}\lfloor rj/N\rfloor
  =H_N(r)+H_{N/p}(r)+e\lambda_p(r).
 \tag{1}
$$

For odd $p$, $(-1)^{\lambda_p(r)}=(r/p)$ is the Legendre symbol. For $p=2$ set $e=\lambda_2(r)=0$.

Here is the precise adaptation of the [comparison proof](comparison.md). Its stated bound on the multiplier does not apply to $p^a$. In §1 of that proof the only possible index primes are $p$ and 2. The latter cannot divide the norm because $Q$ is even and $P$ odd. Off the index the order and unique-place arguments apply unchanged. The root of unity of order $N$ reduces to 1 at $p$, so the unit $E_r$ reduces to $r$. This accounts for the possible Legendre bit. The field argument requires infinite order of the characteristic-root ratio, automatic [under our hypotheses](comparison.md#the-comparison).

For the suffix when $n=2N$, the full sum equals the sign bit of multiplication by $r$ on the units modulo $p^a$, as in §4 of the comparison proof. This group is cyclic of even order. Translation by a generator is an even-length cycle, so the sign character is its unique nontrivial quadratic character, the Legendre symbol modulo $p$. Thus a suffix only toggles $e$. Finally $\Phi_N(2)=(2^N-1)/(2^{N/p}-1)$, and both exponents are at least 3. Both Mersenne numbers are 7 modulo 8, so 2 contributes no Jacobi bit. Multiplicativity and the [Lenstra–Granville inverse formula](seven.md#an-existing-inverse-formula) give (1).

## 2. How to make the middle digits disappear

Choose a power $m$ of $p$ with $m>2$ and $m^2\mid N$. Write $D=N/m$. The point of taking

$$
 r=1+\ell D,\qquad (\ell,p)=1,\qquad \ell D\ \text{even}
$$

is that $r^{-1}\equiv1-\ell D\bmod N$ since $N\mid D^2$. Also $r\equiv1\bmod p$, so even an old prime cannot affect the comparison. The top inverse bit is $[2(\ell\bmod m)\le m]$. In fact the inverse is $1+(m-(\ell\bmod m))D$. At $N/p$ the bit is zero for $m=p$ and otherwise is $[2(\ell\bmod (m/p))\le m/p]$. The weak inequality includes the midpoint when the modulus is even.

Put $d=\lfloor k/D\rfloor$ and $b=k\bmod m$. The exact identity

$$
 \left\lfloor\frac{(1+\ell D)j}{N}\right\rfloor
 =\left\lfloor\frac{\ell j+\lfloor j/D\rfloor}{m}\right\rfloor
$$

suggests grouping $j$ into blocks $tm\le j<(t+1)m$. Since $m\mid D$, the value $d'=\lfloor j/D\rfloor$ is constant within each block. The endpoints divisible by $m$ contribute nothing. On putting $j=tm+u$, the integer $\ell t$ has the same parity for all admitted $\ell$.

**Complete blocks have constant parity.** Let $A=\{0\le u<m:p\nmid u\}$. As $\ell$ varies, the remainders $(\ell u+d')\bmod m$ are permuted on this list. Subtracting the two sums of quotients for $\ell$ and $\ell'$ therefore gives

$$
 \frac{\ell-\ell'}{m}\sum_{u\in A}u
   =(\ell-\ell')\,\frac{|A|}{2}.
$$

The equality pairs $u$ with $m-u$. Since $m>2$ is a prime power, $|A|$ is even, and $\ell,\ell'$ have the same parity. The difference is even.

**Only one partial block remains.** Define
$$
 G_\ell(b,d)=\sum_{\substack{1\le u\le b\\p\nmid u}}
                 \left\lfloor\frac{\ell u+d}{m}\right\rfloor .
$$

Equation (1) requires the following bit to be **constant in $\ell$** for $0\le b<m$, $0\le d<m/2$ arising from the same $k$.

$$
 G_\ell(b,d)+[2(\ell\bmod m)\le m]
 +[m>p]\,[2(\ell\bmod (m/p))\le m/p].
 \tag{2}
$$

For odd $m$ use the even lift of each unit modulo $m$ in $[1,2m)$. For even $m$ use the odd representatives in $[1,m)$. A change of the constant between different choices of $m$ is harmless.

For example at $N=11^3$, $m=11$, we have $D=121$. Both $k=247$ and $258$ give $(d,b)=(2,5)$. At $\ell=12$ and $8$ the partial sums are 15 and 9. The inverse bits are 1 and 0. Thus (2) differs between the two tests, ruling out both cutoffs at once.

## 3. Small bases

For small $p$ we can tabulate (2) directly. If $m=p$ leaves a possibility, a second choice of $m$ can read a longer group of digits.

| $p$ | $m$ | Leading values $d$ surviving for some $b$ |
|---:|---:|---|
| 2 | 4 | 1 |
| 2 | 16 | 0 |
| 3 | 3 | 0 |
| 3 | 9 | 4 |
| 5 | 25 | none |
| 7 | 7 | none |

For 2 the first two rows conflict when $a\ge8$, since the $m=4$ value must be the $m=16$ value divided by four and rounded down. For 3 the next two conflict when $a\ge4$ by division by three. The rows at 5 and 7 apply for $a\ge4$ and $a\ge2$, respectively.

For the seven remaining levels, test (1) for each possible $k,e$ with successive odd $r$ prime to $p$. The following upper limits suffice to leave no pair.

| $N$ | 16 | 32 | 64 | 128 | 27 | 25 | 125 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Last $r$ | 5 | 9 | 11 | 9 | 13 | 13 | 33 |

Both tables are checked by the Lean kernel. The direct check uses the original inverse bits in (1).

## 4. Arbitrary primes from 11 onward

Take $m=p$ and $h=(p-1)/2$. We may assume $b\le h$. Indeed replacing $b$ by $p-1-b$ replaces the omitted tail by a prefix with $\ell$ negated, up to a constant from the full block. Use $u\mapsto p-u$ and the even lift $2p-\ell$. The inverse bit also changes by a constant under negation. This is a symmetry of the necessary test, with no assertion that the reflected digits represent the true cutoff.

Compare $\ell=p+1,p-1$, the even lifts of $1,-1$. For the first, $G_\ell$ is $T=b(b+1)/2$ since $u+d<p$. For the second it is $T-\max(0,b-d)$. Their target bits differ, so $b>d$ and $b-d$ is odd. For any further even lift we require

$$
 G_\ell(b,d)+T=[2(\ell\bmod p)>p].
 \tag{3}
$$

We return to the [fraction idea](seven.md). Tests with small negative numerators locate the cutoff in a narrow range. Denominators 3 and 4 then resolve the remaining residues.

### Reading the finite tables

Use the even lift $\ell=(a+cp)/v$ of $a/v$, with $c=-ap\bmod 2v$. Here $1\le v\le4$, $0<|a|\le3$ and $(a,v)=1$. Since $p^2\equiv1\bmod2v$ and $p>2|a|$, the bit on the right of (3), with $z=c\bmod v$, is

$$
 [2z>v]\ +\ [2z=v,\ a>0]\ +\ [z=0,\ a<0].
$$

The last case accounts for a negative numerator wrapping around zero. We may add $2p$ to a negative lift without changing any bit. The sum $G_\ell$ starts with $A=\sum_{u=1}^b\lfloor cu/v\rfloor$. To get the correction, ask which integer boundaries are crossed by adding $(au+vd)/(vp)$ to $cu/v$.

* For $a=-A_0<0$ in the tests below, $vd<p$. If $A_0 b>vd$, subtract $\lfloor b/v\rfloor-\lfloor d/A_0\rfloor$ for the multiples of $v$ with $A_0u>vd$. If $A_0 b>p+vd$ there is one more subtraction. For $-3/1$ it is $b-\lfloor(p+d)/3\rfloor$. For $-3/2$ it is $\lfloor(b+1)/2\rfloor-\lfloor(p+2d+3)/6\rfloor$, counting odd $u$ with $3u>p+2d$. No other negative test reaches this second boundary.
* For $a>0$ we also have $vd<p$ at the stage of use. For $i=1,\ldots,\lfloor(ab+vd)/p\rfloor$ add
$$
 \left\lfloor\frac{b-s_i}{v}\right\rfloor-
 \left\lfloor\frac{ip-vd-1-a s_i}{av}\right\rfloor,\qquad
 s_i=ip a^{-1}\bmod v .
$$
This counts $u\equiv s_i\bmod v$ with $au\ge ip-vd$. The minus one includes equality. Here $a$ is its own inverse modulo $v$ for all the positive tests used below. The congruence follows by solving $cu\equiv-i\bmod v$.

For the base sum, pairing terms $v$ apart gives period $2v$ modulo two when $v$ is even. Pairing terms $2v$ apart gives period $4v$ in general. The following tables can now be reproduced by substituting the indicated residues. Adding full periods to obtain positive representatives does not affect the bits.

### Three eliminations

**First.** Use $-2,-1/2,-3,-3/2$. Enumerate units $p\bmod12$, $b\bmod4$, $d\bmod12$ with $b+d$ odd. If $3b\le p+2d$ there are no rows, even allowing the tests $b>2d$ and $3b>p+d$ either truth value independently. Otherwise $3b>p+2d$ implies both inequalities since $b<p/2$. The surviving triples are

$$
 (1,2,5),\quad(5,2,9),\quad(7,1,2),\quad(11,1,6).
$$

**Second.** We now have $d<p/4$ and $2b>3d$. Use $1/3,2/3,-2/3$ and lift $b$ modulo 12. If $b+3d<p$ no triple survives, even allowing either value for $2b+3d\ge p$. Otherwise both positive tests have exactly one crossing level and the surviving triples modulo 12 are

$$
 (1,6,5),\qquad (5,2,9).
$$

**Third.** Use $1/4,3/4$ and lift $p,b$ modulo 24, keeping $d$ modulo 12. We have $p\le b+4d<2p$ and $2p\le3b+4d<3p$. For the latter lower bound, $3b+4d>p+6d$ and $6d\ge 2p-2b>p$. Thus the two tests use one and two crossing levels. None of the eight lifts passes both. This contradicts (3).

## 5. What is verified

* [Block.lean](Block.lean) proves the floor identity and the complete-block parity lemma with even cardinality explicit. [Digits.lean](Digits.lean) checks the five finite exclusions by kernel reduction. Its positive crossing formula shifts $p$ by 120 and $b$ by 24 to avoid natural-number truncation. The relevant floor shifts are even. The three elimination tables use the crossing counts just derived.
* The arithmetic comparison, the extraction of (2), the reflection and the connection to the finite tables are written mathematics. There is no end-to-end Lean theorem for this extension. See the [axiom reports](digits-lean.txt).
* [audit_digits.py](audit_digits.py) checks differences of the original Jacobi symbols and unreduced floor sums at actual prime powers, then tests the crossing formulas at every prime from 11 through 199 on all digit pairs reaching each stage. See [output](audit_digits.txt). These samples check signs and equality cases. They do not prove the reduction.

Run with Python 3.10+, SymPy and the Lean 4.24.0 project.

~~~sh
python3 -B audit_digits.py | diff - audit_digits.txt
cd ../../lean
lake env lean ../lucas-frontier/sieve/Block.lean
lake env lean ../lucas-frontier/sieve/Digits.lean
~~~

The question goes back to [Granville, §7](https://arxiv.org/abs/1212.6306). The comparison and the two-digit argument here are research drafts for independent review. No claim of priority is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization, checks and writing.
