# An extra power of two and a transposed quarter interval

**Proof draft for review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$, let $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$, and let $V_0=2,V_1=P$ with the same recurrence. A witness at $n$ is a prime outside $P^2-4Q$ dividing $U_n$ to odd valuation and no earlier positive-index term.

**Claim.** For all odd primes $p<q\le104976$ and integers $c,a,b\ge0$, there is a witness at
$$
                   n=2^c p^a q^b>30 .
$$
When both primes occur, the proof also works above this bound under the interval condition of §1, for instance if the [period test](sparse-steps.md) gives $(q-1)/t\ge64$.

**Squarefree form.** Put $i=\operatorname{rad}n$ and $r=n/i$. The same conclusion holds at the squarefree index $i$ for the sampled coefficients $(V_r(P,Q),Q^r)$ by the [sampling equivalence](index-reduction.md). For example every $r=2^u5^v7^w$ works at $i=70$, including when $Q^r$ is divisible by an arbitrarily high power of two. This does not cover arbitrary pairs with the same second coefficient.

**Idea.** Taking the odd positions of a block amounts to taking the complement of a shorter interval after a change of coordinates. An entire half block can disappear when we identify opposite positions. At that boundary we interchange the input and test multiplier. An earlier quarter-interval obstruction then rules it out for *every* odd squarefree composite radical.

![The half block at 15 and the corresponding change of variables.](sampled-quarter.svg)

## 1. The same test at the odd radical

Use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) for real roots, [the one-prime result](binary-prime.md) for at most one odd prime, and [the earlier proof](sparse-steps.md) when $c\le1$. Henceforth suppose $P^2<4Q$, $c\ge2$ and put $m=pq$, $n=2ms$. When $s=2$, use [the stride-two proof](four-complex.md). Thus $s$ is even and at least four.

We may take $q>100$ since otherwise $m\le10000$, covered by [the earlier finite result](mixed-reflection.md). Write $f_d$ for the indicator of the pairs $\pm1,\ldots,\pm d$ modulo $q$. Our only interval input for $q>100$ is that for any lengths $D,L$ from zero to $(q-1)/2$ and any bit $E$, the function
$$
 E+f_D(x)+f_L(x/p)\qquad(x\in\mathbb F_q^\times/\{\pm1\})
$$
vanishes if it is orthogonal over $\mathbb F_2$ to every translate of the primitive-root sine signature at $q$. This holds through 104976 by [the sparse differences proof, §§2–3](sparse-steps.md#2-the-period-from-a-single-prime) and the supplemental checks for $101\le q\le251$ below. The proof there uses arbitrary lengths.

Assume failure and use the [even comparison, §§2 and 6](mixed-reflection.md). Here are the facts needed before its finite tests. Let $k<n/2$ be the cutoff of the negative signs at unit positions. The only possible odd valuation in the real cyclotomic field occurs at one degree-one place over $q$. Write $E$ for its parity. Projecting to conductor $q$ gives orthogonality of $E$ plus the parity of the prefix through $k$, counted in each opposite pair modulo $q$. The positions here are odd and prime to $m$. Indeed the relative norm of the reference is one modulo four by removing one factor of two. At the exceptional place a sine unit reduces to its multiplier, whose Legendre bit is the full sum of its signs at $q$. This works for either value of $E$.

Fold $k$ modulo $2m$ by reflection to $0\le K\le m-1$. The middle position $m$ is not a unit. In the symmetric interval $[-K,K]$ set
$$
 j=m-2y,\qquad z=\lfloor(m-K-1)/2\rfloor .
$$
The allowed $y$ run from $z+1$ through $m-1-z$ with $(y,m)=1$. In each nonzero residue modulo $q$ the full period has $p-1$ such positions, even. Taking the complement and rescaling by $-2$ therefore gives the centered prefix $[-z,z]$ with the same unit filter. Complete $2m$ blocks had even parity in each opposite pair.

Apply [the two-interval calculation, §§1 and 3](mixed_rigidity.md#1-a-mask-with-two-intervals) to $z$. The lengths are $\min(z\bmod q,q-1-(z\bmod q))$ and $\lfloor z/p\rfloor$. The interval input forces the sum with $E$ to vanish. For $E=1$ the order calculation requires $4p\mid q\pm1$, hence $p<(q-1)/2$, and the same complement exclusion applies. Thus $E=0$ and $z$ is zero or $(m-1)/2$. In the original coordinate the cutoff can be moved to a multiple of $m$ without crossing any unit.

## 2. Why an odd multiple of m is impossible

Here is a lemma for **every odd squarefree composite integer** $m$. There are positive odd integers $x,u$ with $m\nmid x$ and $(u,m)=1$ such that
$$
 \sum_{\substack{0<j<m\\(j,2m)=1}}
 \left(\left\lfloor\frac{uxj}{4m}\right\rfloor+
       \left\lfloor\frac{xj}{4m}\right\rfloor\right)
 \equiv1\pmod2. \tag{1}
$$
Allowing $x$ to have a common factor with $m$ is important.

Suppose instead that all sums vanish. Work modulo two. Say a function on nonzero residues modulo $m$ is constant on gcd classes if it depends only on the gcd with $m$. Let $L_m$ be the units in $(0,m/2)$ and $B_m$ those in $(0,m/4)$, using least positive representatives. Put
$$
 D_m(x)=\sum_{y\in L_m}[(xy\bmod m)<m/4],\qquad
 A_m(x)=\sum_{y\in B_m}[(xy\bmod m)<m/2].
$$
The tests force $D_m$ to be constant on gcd classes. Replace $j$ by $4y-m$ for $y\in L_m$. Their absolute values give the required list once, since exactly one of $j,-j$ is $-m\bmod4$. Negation preserves each sign bit. Take $x=1+8t$ and $u\equiv1\bmod8$ by CRT. The single floor becomes
$$
 \left\lfloor\frac{x(4y-m)}{4m}\right\rfloor
 =\lfloor xy/m\rfloor-2t-[(xy\bmod m)<m/4].
$$
The change of the first floors summed over $L_m$ is zero. Indeed it is the norm sign of $E_u(\zeta_m^x)$, where $E_u(Z)=Z^{(1-u)/2}(1-Z^u)/(1-Z)$. For unit $x$ the permutation by $u$ on all units has even sign since its order divides $\operatorname{lcm}_{p\mid m}(p-1)$ and the group size is divisible by twice this lcm. For nonunit $x$ the unit descends to conductor $m/(m,x)>1$ with even relative degree. See [the norm sign argument](../missing.md#2-cancel-the-extra-signs). Thus $D_m(ux)=D_m(x)$. Units act transitively on each gcd class.

## 3. Transpose the two intervals

For $d=(x,m)$ write $m=dh$, $x=dz$, so $h>1$ and $z$ is a unit modulo $h$. Up to additive constants depending only on $m,d$ we have
$$
 D_m(dz)=\sum_{w\mid d} D_h(wz)+c_d,\qquad
 A_m(dz)=\sum_{w\mid d} A_h(wz)+c'_d. \tag{2}
$$
Indeed expand the coprimality conditions at $d$ by inclusion-exclusion and put $y=wi$. In the first sum $i<(d/w)h/2$, giving complete periods and a half. In the second $i<(d/w)h/4$, giving complete periods and a quarter or three quarters. Complete periods give a constant since multiplication by $wz$ permutes units modulo $h$. For three quarters subtract the last quarter from a full period. Reflecting this last quarter switches the half test to its complement, changing only a constant. Here we used $(d,h)=1$ and oddness.

At a unit $v\bmod h$, substituting $j=vi$ shows $D_h(v)=A_h(v^{-1})$. Therefore
$$
 \sum_{w\mid d} D_h(wz)
   =\sum_{w\mid d} A_h\big((dz)^{-1}(d/w)\big).
$$
As $z$ varies, $(dz)^{-1}$ runs through **all** units modulo $h$. By (2), $A_m$ too is constant on gcd classes.

Finally let $a$ be odd, $m\nmid a$, and choose $y$ with $2y\equiv a\bmod m$. Then
$$
 \sum_{j\in B_m}\lfloor aj/m\rfloor
 = |B_m|+A_m(y)+\sum_{j\in B_m}j\pmod2.
$$
Indeed $(a-2y)/m$ is odd. The sum on this first quarter is constant on gcd classes of $a$. So is the sum on the whole lower half by the same norm sign calculation (odd representatives differing by $2m$ give the same parity). Subtracting gives constancy for the **upper quarter**
$$
 W_m(a)=\sum_{\substack{m/4<j<m/2\\(j,m)=1}}\lfloor aj/m\rfloor\bmod2.
$$
This contradicts the [Lean-checked quarter obstruction](../../lean/FirstPrimes/QuarterObstruction.lean), theorem **witness**, which gives two odd arguments of equal gcd for which the changes of $W_m$ under one unit multiplier differ. Thus (1) holds.

## 4. Returning to the sampled sequence

Since $E=0$, the top cyclotomic factor is a signed square. The norm to the real cyclotomic field of conductor $4m$ has even valuations at every odd place and is one modulo four. Indeed $n/(4m)=s/2>1$, and on removing any prime of this quotient the trace of the root sum is zero since all lifts are primitive. Thus the [lower comparison](mixed-reflection.md#2-where-the-prefix-ends) applies against **every** unit $E_u(\zeta_{4m}^x)$ of (1). Even for nonunit $x$ this is a unit, as the denominator and numerator of its geometric series quotient differ by conjugation at the reduced conductor. The real bit must vanish. It is precisely the floor sum in (1) through the original cutoff. Its summand is periodic modulo $4m$ and invariant under negation. Whole periods cancel and reflection takes a cutoff at $3m$ to the one at $m$. Thus every odd multiple of $m$ contradicts (1).

The remaining cutoff is a multiple of $2m$. If both odd primes repeat, use [the square exclusion](squareful.md). Otherwise apply [the inverse-slope test](reflection-bound.md#1-what-this-proves-for-lucas-sequences), case (M). The largest odd prime occurring exactly once exceeds the product of the other such odd primes. If it is at least seven this contradicts §3 there. Otherwise $q>100$ repeats and $\varphi(q)>5$ exceeds the product of the singleton primes, contradicting §2 there. This closes the proof.

## Verification and limits

[QuarterSample.lean](QuarterSample.lean) verifies the floor identity, the transposition including the divisor exchange, and the contradiction using the existing quarter obstruction **given** the reduced-row hypotheses. The reduction formulas, arithmetic and final witness implication are on paper. In the [Lean project](../../lean/) with mathlib available run

~~~sh
lake build FirstPrimes.QuarterObstruction
lake env lean ../lucas-frontier/sieve/QuarterSample.lean
~~~

The checked declarations use only propext, Classical.choice and Quot.sound. In this directory, run the [additional checks](audit_sampled_quarter.py) and the earlier finite check with Python 3 and SymPy.

~~~sh
python3 -B audit_sampled_quarter.py
python3 -B audit_sparse_steps.py
~~~

This uses the linked drafts, including the proof for small radicals. It gives no guarantee at an arbitrary large pair outside the interval condition, or for unrelated sampled coefficients. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and Lean formalization.
