# Exact density of the projected test at 105

**Update.** The [paired test](bridge.md) now eliminates every surviving case at 105 in a separate proof draft. The exact count here concerns the smaller field alone.

**Draft for independent review.** Use the unit characters and notation of [the projection argument](projections.md). For $h=105$ the relative density among primes $q\equiv209\bmod420$ for which **every unit in the projected test passes at a common cutoff and prime ideal** is exactly
$$
 \frac{3456}{2^{22}}=\frac{27}{32768}\simeq 0.0824\%.
$$
This is an upper bound on the relative upper density of failures of the Lucas witness assertion, with coefficients allowed to vary. There is no lower bound here on the occurrence of actual failures.

![Counting the surviving characters for the cofactor 105](projections.svg)

## 1. All pairs and all primes above a rational prime

For any odd squarefree composite $h$ let $G=\operatorname{Gal}(K/\mathbb Q)$, $D=\varphi(h)/2$, and let
$$
 \mathcal T=\{(J S_a S_b)\circ\sigma:
     0\le a,b\le D,\ a+b\text{ odd},\ \sigma\in G\}.
$$
In the progression $q\equiv2h-1\bmod4h$ the relative density of projected passes is
$$
 |\mathcal T|/2^{D-2}. \tag{1}
$$
Indeed the two prescribed values on $-1,\delta$ are unchanged on passing to conjugates. For the latter, $\sigma(\delta)/\delta$ is a square in $K$, as seen by squaring the real quotient $(\zeta_h^s-\zeta_h^{-s})/(\zeta_h-\zeta_h^{-1})$ for the automorphism induced by $s$. The residue characters at the $D$ primes over a rational prime are exactly the translates of any one of them, counting repetitions. Thus either all $D$ belong to $\mathcal T$ or none do. An ideal's character belongs to $\mathcal T$ exactly when some ideal over the same prime satisfies the target equation for a pair. The prime-ideal equidistribution in §3 of the projection argument now gives (1) with no further factor of $D$.

All these pairs are achievable. Choose $y_i$ in $[0,(h-1)/2]$ with exactly $i$ positive positions up to $y_i$ coprime to $h$, taking $y_0=0$. For $q>2h$ set
$$
 k=q y_b+((y_a-q y_b)\bmod h).
$$
Then $k<hq/2$, $k\bmod h=y_a$ and $\lfloor k/q\rfloor=y_b$. This gives the required two prefixes. The coefficient construction in §4 of the projection argument works with consecutive positions $k,k+1$ in place of $1,2$. Indeed $k>0$ by opposite parity and $k<(hq-1)/2$ since equality would give both ends $(h-1)/2$. Hence the two cosine thresholds are distinct and strictly inside $(0,4)$ after applying $2\pm 2\cos(\cdot)$. For either index separately, an interval of length proportional to $P^2$ for $Q$ remains at fixed $hq$. The same congruences give valuation one at the selected prime and leave the other odd valuations uncontrolled.

## 2. The count at 105

Here $D=24$. The field $K$ contains $\mathbb Q(\sqrt{21})$, since the quadratic subfields of $\mathbb Q(\zeta_3)$ and $\mathbb Q(\zeta_7)$ contain $\sqrt{-3}$ and $\sqrt{-7}$ respectively. For an elementary check, $\zeta_3-\zeta_3^{-1}$ and $1+2(\zeta_7+\zeta_7^2+\zeta_7^4)$ square to $-3$ and $-7$. No unit of $\mathbb Q(\sqrt{21})$ has norm $-1$, since $x^2-21y^2=-4$ is impossible modulo 3. By transitivity of the norm every unit of $K$ has norm $+1$, so $S_D=S_0$. We need only unordered pairs $0\le a<b<D$ of opposite parity, giving $12\cdot12=144$ pairs and $144\cdot24=3456$ possible characters in $\mathcal T$.

To distinguish them, write $\zeta=\zeta_{105}$ and use
$$
 E_r(\zeta)=\zeta^{(1-r)/2}(1-\zeta^r)/(1-\zeta)
$$
for odd units $r\bmod210$, **and the conjugates of $E_3(\zeta)=1+\xi_{105}$**. The extra unit resolves the last coincidences. Even though $3$ divides $105$, both $1-\zeta^3$ and $1-\zeta$ are units since $\Phi_{35}(1)=\Phi_{105}(1)=1$. Their ratio times a root of unity lies in $K$.

For $\sigma_s$ represented by an odd unit $s<105$,
$$
 \sigma_s(E_r)=E_{sr}/E_s,\qquad
 \sigma_s(\sigma_z(E_3))=\sigma_{sz}(E_3).
$$
The sign bit of $E_r$ at position $0<j<h/2$ is $\lfloor rj/h\rfloor$ modulo two, with $r$ reduced modulo $2h$. The sign bit of $\sigma_t(E_3)$ there is $[h<3(tj\bmod h)<2h]$ by the cosine formula. For $S_a S_b$ use only positions numbered $a+1$ through $b$ in the list coprime to $h$.

For the reference, the [script](projcount.py) verifies by trial division and the Möbius product that
$$
 \Phi_{105}(2)=29191\cdot106681\cdot152041
$$
is a product of three distinct primes. At each of them $2$ has order $105$. Since $R_h$ has that norm and $\xi_h$ reduces to $5/2$ at its primes, each factor gives a single degree-one place and the real expressions can be evaluated with $\zeta=2$. Thus evaluate $E_r$ by the geometric sum and $\sigma_t(E_3)$ by $1+2^t+2^{-t}$. Take quadratic characters by Euler's criterion. The script cross-checks the first list against the [inverse formula](seven.md#an-existing-inverse-formula) summed over the divisors of $h$ greater than one, as in [the comparison](compression.md#arithmetic-inputs).

Running `python3 -B projcount.py` gives

~~~text
Reference comparisons: 48
Orbit entries: 3456
Distinct restrictions: 3444
Multiplicity histogram: [(1, 3432), (2, 12)]
Distinct restrictions including conjugates of E_3: 3456
~~~

Equality of unit characters would imply equality of their values on this list. All 3456 are distinct, proving (1) gives the stated exact density without needing generators of the full unit group. The computation is part of this proof. The equidistribution, arithmetic comparison and realization arguments remain subject to the dependencies of the projection draft.

[Verification output](projcount.txt). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, writing and verification. No priority claim is made.
