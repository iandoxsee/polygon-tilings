# A power of two detects every proper prefix

**Follow-up.** The [one-third](thirds.md) and [one-sixth](sixths.md) arguments close the remaining angle ranges. See [the digit argument](lifted-digits.md) and [the resulting linear bound](linear.md).

**Proof draft for independent review.** At a prime conductor the signs of the cyclotomic units need not span the entire space. We only want to detect a prefix. A single unit and its translates by inverse powers of two suffice.

## The interval theorem

Take any odd $q\ge5$ prime to 3. Write $h=(q-1)/2$ and $s=\lfloor q/3\rfloor$. For a unit $r$ modulo $q$ put
$$
 J_r(j)=[q<3(rj\bmod q)<2q],\qquad P_k(r)=\sum_{j=1}^k J_r(j)\pmod2.
$$
The residue is least nonnegative. This is the sign bit of $1+2\cos(2\pi rj/q)$ at position $j$. For **every** $0<k<h$ there is a power of two $b\le q$ with
$$
 P_k(b^{-1})\ne P_k(1). \tag{1}
$$
The sum uses all positions. We will take $q$ prime to apply this directly to the units of the conductor. No rank hypothesis enters.

![Two cutoffs detected by inverse powers of two modulo 29.](dyadic.svg)

Below one third a small perturbation of a rational slope cannot cross a boundary. Above one third we count from the opposite end. Its distances are odd half steps, which explains a factor of two in the second test.

### Lower third

For $d=2^i$, $i\ge1$, choose a positive odd lift $r=(1+cq)/d$ of $1/d$. Then $c$ is odd. For $1\le j\le s$,
$$
 J_r(j)\equiv\left\lfloor\frac{3rj}q\right\rfloor-\left\lfloor\frac{rj}q\right\rfloor
 =\left\lfloor\frac{3cj}d\right\rfloor-\left\lfloor\frac{cj}d\right\rfloor\pmod2.
$$
Indeed $3j<q$, so both added fractions are strictly less than $1/d$. The last bit is periodic modulo $d$. It indicates the middle third of the residues $cj\bmod d$. Its weight in a complete period is odd by reflection, since $d/2$ is selected and zero is omitted.

Take $d$ to be the largest power of two dividing the even one of $k,k+1$. There is an odd number of periods through that even endpoint. If the endpoint is $k+1$, its last periodic bit is zero. Thus $P_k(1/d)=1$ whereas $P_k(1)=0$.

In fact **any two different lengths** $0\le u<v\le s$ give different values for some inverse power of two. For equal parity use the exact power of two dividing $v-u$. For opposite parities use that dividing $u+v+1$. In the latter case sum the periodic bit from $-u$ through $v$. The summand at zero is zero and negative positions reflect to positive ones, so $P_u(1/d)+P_v(1/d)=1$. The corresponding sum at multiplier one is zero.

### Upper third

Let $s\le k<h$, $L=h-k$ and $d$ the largest power of two dividing $L$, possibly 1. The full sum $P_h(r)$ is independent of $r$ by permutation of opposite pairs. It is enough to change the sum in the tail $k<j\le h$, whose original bits are all one.

Choose a positive odd lift $r=(1+cq)/(2d)$. Put $x=q-2j$. The tail gives the odd integers $1,3,\ldots,2L-1$, all satisfying $3x<q$. Now
$$
 \frac{rj}{q}=\frac{r-1}2+\frac{2d-cx}{4d}-\frac{x}{4dq}.
$$
The corresponding expression for $3r$ uses $(3r-1)/2$ and $3cx,3x$ in place of $cx,x$. Both main numerators are odd, so neither perturbation changes its floor. The integer terms differ by the odd number $r$. Thus the change from the original bit one is
$$
 \left\lfloor\frac{2d-3cx}{4d}\right\rfloor-
 \left\lfloor\frac{2d-cx}{4d}\right\rfloor\pmod2.
$$
It is the sign bit of $\cos(3\pi cx/(4d))/\cos(\pi cx/(4d))$. This is an even function of $cx$, periodic modulo $4d$. In each block of $d$ consecutive odd positions starting at $2di+1$, the residues represent all odd classes up to sign, even after multiplication by $c$. The weight is therefore the number of odd $y$ with $2d/3<y<2d$. For $d=1$ this is one. For even $d$ it is $d$ minus the nearest integer to $d/3$, odd since that integer is $(d\pm1)/3$. The $L/d$ blocks have odd total weight, proving (1).

## Consequence for complex-root Lucas sequences

Let $P,Q$ be nonzero coprime integers with $P^2<4Q$ and nontorsion root ratio. Let $\theta=\arccos(|P|/(2\sqrt Q))$. A witness is a prime outside the discriminant first appearing at the specified positive index to odd order in $U_0=0,U_1=1,U_{n+2}=P U_{n+1}-Q U_n$.

**For every fixed sequence with $PQ$ even, every sufficiently large prime $q$ gives witnesses at both $q$ and $2q$.** Specifically, for $P$ even or $4\mid Q$, take $q\ge5$ prime with
$$
 q>\frac{\pi}{\min(\theta,\pi/2-\theta)}.
$$
For $Q\equiv2\pmod4$ use $q\ge29$ by the [earlier seven tests](seven.md).

More generally at $n=q^e$ or $2q^e$, $e\ge1$, $q\ge5$ prime, assume $PQ$ even and either $e\ge2$ or $Q\not\equiv2\pmod4$. Put $\rho=\theta/\pi$ or $1/2-\theta/\pi$ respectively. Failure forces
$$
 \lfloor q^e\rho\rfloor\equiv 0,-1,\text{ or }h\pmod q,
 \qquad \|2q^{e-1}\theta/\pi\|<2/q. \tag{2}
$$
Only a necessary condition is claimed for varying $e$. The separate [prime-power theorem](digits.md) is stronger for $Q\equiv2\pmod4$.

**Proof.** Use just [§1 of the angle comparison](angle-lock.md#1-what-is-being-measured), with $N=q^e$, $a=1$. That comparison uses neither the size nor the rank bound. The only possible old place of the Lucas form at failure lies over $q$. The reference is 1, a signed $2\pm\xi_N$, or $5-2\xi_N$ in the repeated case with $Q\equiv2\pmod4$. The former references have constant signs and no odd exceptional place except possibly above $q$. The last has relative norm 1 modulo four at conductor $q$. Test the translates of $1+\zeta_q+\zeta_q^{-1}$ in the top field. They reduce to 3 at $q$, independently of the translation. Thus the sum of $J_r$ over the negative embeddings is constant in $r$. A suffix can be complemented since the full sum is also constant.

The resulting prefix of length $k=\lfloor N\rho\rfloor$ omits multiples of $q$. Complete blocks of length $q$ have even weight by reflection. A remainder $v>h$ gives exactly the same parity as the prefix through $q-1-v$ by reflection. Hence (1) proves the three residues in (2). The distance bound follows by considering the three unit-width cells, with $2q^{e-1}\rho$ differing up to sign from $2q^{e-1}\theta/\pi$ by an integer. At exponent one the displayed size bound puts both cutoffs strictly between 0 and $h$.

**Odd coefficients.** Here the reference supplies a second prefix. Fold each of the cutoffs $\lfloor N\rho\rfloor$ and $\lfloor N\rho_0\rfloor$ modulo $q$ as above, where $\rho_0=1/3$ or $1/6$ from the comparison. If both folded lengths are at most $s$, the lower-third result forces exact equality of the lengths. Indeed the two sums would differ by a constant in $r$, zero at 1. We have not proved the corresponding claim for all pairs of cutoffs.

## Checks

[The integer audit](audit_dyadic.py) tests the prescribed multiplier on 212,268 proper prefixes across 532 moduli, and checks 390,797 pairs of lower cutoffs at primes below 500. Run `python3 -B audit_dyadic.py`. These tests compute the middle-third indicator directly. The proofs above are on paper. The [periodic word formalization](periodic-words.md) concerns a separate step. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with these arguments and checks. This draft awaits independent review and makes no priority claim.
