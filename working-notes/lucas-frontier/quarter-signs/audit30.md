# Audit of half-depth reconstruction and angular separation

The [half-depth bound](half-depth.md), [Newton update](lift29.md) and [angular argument](geometry29.md) pass the checks below. The main issue is logical. **Knowing a tiny representative that passes the Newton test for a proposed modulus does not show that its square accounts for the entire primitive part.** The example below demonstrates this even in the real-root range of the bound.

## A small representative with the wrong modulus

Set $P=4$, $Q=3$, $n=1{,}006{,}002$ and $m=1{,}006{,}003$. The characteristic roots are 3 and 1, so $U_j=(3^j-1)/2$. The discriminant is 4, and the height $B=\max(P^2/4,|Q|)$ is 4. Set $r=310{,}854{,}619$.

Both $m$ and $r$ are primes of first rank $n$. At $m$ the valuation is exactly two. At $r$ it is exactly one. Here is a reproducible integer certificate. The three proper-index exponents suffice because every proper divisor divides one of them.

```python
from math import isqrt

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))

n, m, r = 1006002, 1006003, 310854619
assert n == 2 * 3**2 * 55889
assert all(prime(p) for p in (55889, m, r))
for p in (m, r):
    assert pow(3, n, p) == 1
    assert all(pow(3, n // d, p) != 1 for d in (2, 3, 55889))
assert pow(3, n, m**2) == 1
assert pow(3, n, m**3) == 717092505034537041
assert pow(3, n, r**2) == 34040887010918362
```

Thus $m>8B^2$, $m^2\mid T$ and $m^2$ is even the **exact** power on its support. The initial residue $Q/P^2$ modulo $m$ has a unique representative of height at most $B$ up to sign of $P$. The same representative passes its Newton lift by [update_iff](Newton29.lean). Nevertheless $r\mid T/m^2$ to odd order. This is a counterexample to the proposed inference from a partial modulus, and satisfies the desired Lucas rule.

## Recovering exactness from an independent size estimate

Suppose $n>30$, $m\ge1$ and $m^2\mid T$. Put $D=T/m^2$, $N=\operatorname{lcm}(2,n)$ and $K=\operatorname{lcm}(8,2N)$. Every divisor of $T$ is congruent to $1$ or $-1$ modulo $N$, by [divisor_neighbor](Audit28.lean) and oddness. In particular all primes of $D$ are at least $N-1$.

* $D<N-1$ implies $D=1$.
* $1<D<(N-1)^2$ implies $D$ is prime. It supplies an odd valuation in $T$, possibly higher than one if that prime also divides $m$. It supplies multiplicity one when $\gcd(D,m)=1$.
* In a failure $D=w^2$ with $w\mid T$. Hence $D\equiv1\pmod K$, since $w\equiv\pm1\pmod N$ and $w$ is odd. The same applies to $m^2$, so $T\equiv1\pmod K$ is a necessary test.

There is a stronger conditional certificate from one additional digit. Write $g=\gcd(n,L)$ and $O$ for the old lcm, so $|U_n|=gOT$. Since $m$ is supported on primitive primes, $\gcd(m,gO)=1$. For any $a\ge1$ the **signed** test
$$
 U_n\equiv \operatorname{sgn}(U_n)\,m^2gO\pmod{m^{2+a}}
$$
is equivalent to $D\equiv1\pmod{m^a}$. The sign is fixed by the actual recurrence. Permitting either sign weakens this conclusion. Pair the signed test with $T\equiv1\pmod K$. As $m^2\equiv1\pmod K$ and $(m,K)=1$, a nontrivial remainder must satisfy
$$
 D\ge1+K m^a.
$$
Consequently **$T<m^2(1+K m^a)$ and both congruences certify $T=m^2$**. Without the sign choice the generic bound on this argument is only $D\ge m^a-1$ for $m^a>2$. An independent upper bound on $T$ is needed for a useful early exit.

For a putative failure there is an additional constraint. If $D=w^2>1$, the signed test forces $w\equiv\pm1$ modulo every odd prime power $A$ exactly dividing $m^a$. The signs can differ between prime powers. Since $w$ is odd, $w\ge2A-1$ for each such $A$. A sharper finite calculation uses all coprime partitions $m^a=uv$ and both choices of sign modulo $N$, solving $w\equiv1\bmod u$, $w\equiv-1\bmod v$, $w\equiv\pm1\bmod N$. The least positive representative greater than one among these classes is a lower bound when $D>1$. This step does not assume that $w$ is globally $\pm1$ modulo a composite $m^a$.

One can obtain a stronger bound without solving the congruences. Write $w\equiv e\pmod N$ with $e\in\{1,-1\}$. Assign $m^a=uv$ so that $u\mid w-e$ and $v\mid w+e$. Then $w-e=Nus$ and $w+e=vb$ for positive integers $s,b$. Every prime of $v$ is $\pm1$ modulo $N$, so $b\equiv\pm2\pmod N$. Unless $b=2$ this gives
$$
 D=1+N m^a s b\ \ge\ 1+N(N-2)m^a.
$$
The exception has the explicit form $w=2v-e$ for a divisor $v$ of $m^a$. This is a bound for a residual **square** only. It cannot certify exactness when the unknown cofactor might be nonsquare.

These are uniform criteria for auditing a proposed modulus. They leave the main difficulty of finding or excluding a candidate accounting for the entire primitive part.

## Analytic and local checks

* In [resonance](Resonance29.lean) the logarithmic costs of the index correction, the old terms and $64B^4$ add to $(n-\varphi(n)/12)\log H$. Opposite real signs pose no problem because the modulus gap is $|P|$. For nonreal roots the primitive polynomial for $b/a$ has content one by coprimality and its two conjugates have modulus one. Thus the logarithmic height is $\tfrac12\log Q$. Substitution in the quoted Baker–Wüstholz estimate gives constant $18\cdot6\cdot8\cdot64^4\log 8<3.02\cdot10^{10}$. The modified heights and loss of $\log 2$ fit within $10^{12}$. The special case of a zero coefficient of $\log(-1)$ follows from the polynomial at 1. At $10^{17}$, $n/((1+\log_2 n)\log(4n))>4.29\cdot10^{13}$. The estimate is on paper for nonreal roots.
* The Newton equation divides only by units on the support of $m$. Terms discarded include both $(Q-xP^2)^2$ and $(Q-xP^2)U_n(P,xP^2)$. Congruence with $Q$ modulo $m$ makes the second term divisible by $m^2$. The hypothesis $m^2\mid T$ is already sufficient for this computation. The real approximation error independent of $m$ instead uses $T=m^2$. With a partial modulus the same argument leaves a factor $D$ on the right.
* In [geometry29](geometry29.md) the assumption $t$ odd and the odd square root of the primitive part ensure that $B$ and the congruent $B_0$ are dyadic units. Away from the conductor a prime over a rational divisor of $B$ is uniquely specified by the trace, since $Q$ is invertible there and the trace generates the integer ring. The correction-prime and reference-factor conditions on the multipliers handle nontrivial reductions of $\zeta$. Reduction to 1 requires the extra square or sign argument in the text.
* At the second threshold the specified $D\equiv n+h\bmod h^2$ is needed at primes dividing both $h$ and $n$. Dividing $jn\pm kD$ by $h$ gives $\pm k$ modulo these primes. The switch test has strict error less than $1/D$ under $HmD<n$, so it misses no off-grid switches. The square version follows from $|b^2-z^2|<3Hz<z^2/m$. These statements use the notation local to the angular argument.
* In the ordinary-square extension for odd prime-power conductor, the norm character is at most quadratic. If it is nontrivial on the progression then its prime modulus misses $8h$. The Burgess estimate with the stated parameters saves a power because $7/288>13/576+1/2000$. This gives $m\gg n^{17/24}$ in the character case. The even-$P$ coefficient band genuinely forces a nonempty crossing, since its lower angular distance times $n$ grows at least as a positive power, while the inclusion-exclusion gap is $n^{o(1)}$. That earlier consequence assumed $t=1$ and sufficiently large $n$. The [new argument](geometry30.md) addresses the correction separately.

The external logarithm estimate, reciprocity argument and character sum estimate remain paper inputs. This audit does not promote them to Lean results.
