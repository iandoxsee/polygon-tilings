# A coefficient-independent bound for all indices supported on the first six primes

**Computer-assisted proof draft for review.** Take nonzero coprime integers $P,Q$ with $Q\equiv2\bmod4$. Put $U_0=0$, $U_1=1$ and $U_{i+2}=P U_{i+1}-Q U_i$. A witness at $n$ is a prime away from $P^2-4Q$ that first divides the sequence at positive index $n$ and occurs there to odd order.

For either discriminant sign there is a witness at each **$n>30$** satisfying **at least one** of the following.

* All prime factors of $n$ are at most 13, with arbitrary exponents.
* $n\le20000$.

The bound 30 is necessary already at $(P,Q)=(1,2)$, where $U_{30}=-5^2\cdot11\cdot89$ and those primes occur earlier at 6, 10 and 15. The real-root conclusion is already known in full from [Granville, Theorem 3](https://arxiv.org/abs/1212.6306). We focus on the complex-root case. The number 13 is a choice for a finite certificate. The method applies to other sets of index primes but we do not know that the tests will always succeed.

**Idea.** A missing witness requires a single cutoff in a long list of signs. A repeated prime $p$ allows us to vary the slope of the test by multiples of $N/p$. That may give too little information, especially for $p=2$ or 3. Vary it instead by multiples of $N/p^i$ when $p^{2i}\mid N$. This leaves a larger but still fixed table. The sizes of all other exponents disappear too.

![Only two small numbers from the cutoff are needed, even for indices with arbitrarily large exponents.](deep-digits.svg)

## 1. The necessary comparisons

Use $N=n/2$ when $n\equiv2\bmod4$, otherwise $N=n$. Let $q$ be its largest prime and $H=N/q^{v_q(N)}$. Take positive odd $r$ prime to $N$. Work modulo two with
$$
 F_r(k)=\sum_{\substack{1\le j\le k\\(j,N)=1}}\lfloor rj/N\rfloor,\qquad
 J_r=\sum_{w\mid\operatorname{rad}(N)} h_{N/w}(r),
$$
where $h_1=0$ and for $v>1$,
$$
 h_v(r)=[2(r^{-1}\bmod v)>v]+[v=2] (r-1)/2 .
$$

Under failure, one integer $0\le k<N/2$ must satisfy the following comparisons for all $r$. We use the [cyclotomic comparison proof](comparison.md) with the [general order and reference calculation](compression.md#arithmetic-inputs).

* For $N$ an odd prime power, $F_r(k)+J_r=e[(r/q)=-1]$ with a fixed bit $e$.
* For $N$ a power of two, or $H>1$ dividing neither $q-1$ nor $q+1$, $F_r(k)+J_r=0$.
* Otherwise $H>1$ and $F_r(k)+J_r$ depends only on $r\bmod 2H$, vanishing at 1.

Indeed no index prime except $q$ can divide the cyclotomic factor, and two is impossible since $Q$ is even. If $q$ is odd, the reduced $N$th root at $q$ has order $H$, which must divide $q\pm1$ for a contribution. At $H>1$ the test unit $z^{(1-r)/2}(1-z^r)/(1-z)$ therefore reduces to a function of $r\bmod 2H$. At $H=1$ it reduces to $r$. When $n=2N$ the conversion of a suffix to a prefix contributes zero except at an odd prime power, where it contributes one Legendre bit. The inverse formula for the reference includes the correction at $v=2$ because 2 is a nonsquare modulo 3.

## 2. Taking several digits together

Choose $t=p^i$ with $i\ge2$, $t^2\mid N$, $t/p\ge3$. If $p\ne q$, assume $t^2>q+1$. Set
$$
 D=N/t,\qquad S=\operatorname{rad}(N)/p,\qquad B=tS .
$$
Thus $B\mid D$. Use one lift $\ell$ of each unit modulo $t$, even in $[1,2t)$ for odd $p$, least positive for $p=2$. Set $r=1+\ell D$. These are odd units modulo $N$. The comparisons all give $F_r(k)=J_r$. When $p\ne q$ the possible old prime is excluded by $t^2\mid H$. When $p=q$ is odd, $r\equiv1\bmod 2H$ and $r\equiv1\bmod q$.

Since $N\mid D^2$, the inverse of $r$ is $1-\ell D$ modulo $N$. For $w\mid pS$, the least positive representative modulo $N/w$ is
$$
 1+(-w\ell\bmod t)D/w .
$$
Here $D/w\ge t/p\ge3$, so the leading 1 affects the upper-half test only at the midpoint. In particular
$$
 J_r=\sum_{w\mid pS}[0<2(w\ell\bmod t)\le t].
$$

For the floors write
$$
 \lfloor rj/N\rfloor=\left\lfloor\frac{\ell j+\lfloor j/D\rfloor}{t}\right\rfloor .
$$
Split $0,\ldots,k$ into blocks of length $B$ starting at multiples of $B$. We may add 0 because it is excluded by the coprimality condition. The inner floor is constant within each block. Translating a block back to zero changes each quotient by a multiple of $\ell S$ with parity independent of the lift.

On a full block with inner floor $d'$ the residues of $\ell j+d'$ modulo $t$ over the allowed positions form a fixed multiset. Each unit modulo $t$ occurs $\varphi(S)$ times before the shift, by the Chinese remainder theorem. Thus for two lifts $\ell,\ell'$ the difference of the floor sums on the translated block is exactly
$$
 \frac{\ell-\ell'}t\sum_{\substack{1\le j<B\\(j,B)=1}}j
 =(\ell-\ell')S\varphi(B)/2 .
$$
This is even since $\ell-\ell'$ and $\varphi(B)$ are even. Hence every complete block contributes a bit independent of the lift.

Put $d=\lfloor k/D\rfloor$ and $b=k\bmod B$. A necessary condition is that
$$
 \sum_{\substack{1\le j\le b\\(j,B)=1}}\left\lfloor\frac{\ell j+d}{t}\right\rfloor
 +\sum_{w\mid pS}[0<2(w\ell\bmod t)\le t]
 \tag{1}
$$
be **constant in $\ell$**. This extends the [single-digit test](mixed-digits.md) to any depth meeting the conditions above. It needs neither the other exponents nor the exponent of $p$ beyond its lower bound.

## 3. The finite certificate

Use these parameters.

| $p$ | $i$ | $t$ | Trigger $v_p(N)\ge 2i$ |
|---:|---:|---:|---:|
| 2 | 7 | 128 | 14 |
| 3 | 4 | 81 | 8 |
| 5 | 3 | 125 | 6 |
| 7 | 2 | 49 | 4 |
| 11 | 2 | 121 | 4 |
| 13 | 2 | 169 | 4 |

For a row that triggers, $t^2>q+1$ since $q\le13$. For each row use all 32 subsets of the other five primes to form $S$. For $0\le d<t/2$, start with the vector of the second sum of (1), then sweep $b$ from 0 to $B-1$, toggling the corresponding bits of the first sum at each unit. Only $j\bmod 2t$ matters for the toggles. No vector at any step is constant. This is the first part of [the Python certificate](audit_deep_digits.py).

For the rest, take all exponent tuples below the triggers. Omit $v_2(N)=1$, keep odd $N>15$ and even $N>30$. This gives 39,921 conductors. Apply the existing [compressed test](compression.md) with all eligible odd slopes up to each bound, retaining only conductors it cannot reject. That test sweeps rational crossings of each floor sum, with a second level to cancel the old prime when necessary.

| Slope bound | Remaining |
|---:|---:|
| 17 | 39165 |
| 29 | 31760 |
| 41 | 17306 |
| 59 | 2820 |
| 89 | 54 |
| 131 | 2 |

The remaining conductors are 21 and 36. Both are excluded by the following separate check.

## 4. The initial range

The [direct certificate](audit_conductors.cpp) applies §1 to all 14,985 conductors $N\le20000$ with $N$ odd above 15 or $4\mid N$ above 30. For each allowed bit $e$ where applicable, start with cutoff 0 and the unit positions below $N/2$. These represent every distinct prefix. Test odd units $1\le r<2N$ in order, dropping cutoffs that give a different bit from the first test in that residue class modulo $2H$ in the last case of §1. In the first two cases compare with $r=1$, including the Legendre correction when specified. Stop early on an empty list.

The only survivor is $N=23$, $k=6$, $e=1$. Here $n>30$ forces $n=46$. As in [the squarefree proof](squarefree-complete.md), the suffix itself contributes one Legendre bit. The old prime 23 must therefore have even valuation. Without a witness the homogeneous cyclotomic factor $C_{46}=\Phi_{46}(\alpha,\beta)$ would be a negative square, since $11-6=5$ conjugates are negative. But $4Q-P^2$ is positive and 3 modulo four. At a prime $\ell\equiv3\bmod4$ dividing it, the roots coincide and $C_{46}$ reduces to $(P/2)^{22}$ since $\Phi_{46}(1)=1$. This is a nonzero square, impossible for a negative square.

## Reproduction and limits

Run in this directory with Python 3.10 or later and C++17. Keep assertions enabled.

~~~sh
python3 -B audit_deep_digits.py
g++ -O3 -std=c++17 audit_conductors.cpp -o /tmp/lucas-conductors
/tmp/lucas-conductors
~~~

This is a finite proof conditional on the linked comparison and compression arguments, without an end-to-end Lean proof. We make no priority claim. Neither enlarging the interval nor adding individual prime bases proves [Granville's general conjecture, §7](https://arxiv.org/abs/1212.6306). A difficulty for a fixed $t$ is that a further prime congruent to 1 modulo $t$ can cancel the entire reference sum in (1) by pairing divisors. The empty final block then passes this test.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments and checks.
