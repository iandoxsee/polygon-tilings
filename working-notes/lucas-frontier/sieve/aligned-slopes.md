# Two slopes with identical floors

**Proof draft for independent review.** Let $P,Q$ be nonzero coprime integers with $Q\equiv2\pmod4$. Take $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. A witness is a prime outside $\Delta=P^2-4Q$ first dividing the sequence at the given index, to odd order. Write $C_n=\Phi_n(\alpha,\beta)$ for the homogeneous cyclotomic factor in the characteristic roots.

Let $m$ be odd, squarefree and composite, $q$ its largest prime, and $M=m/q$. At $n=8m$, **failure requires**
$$
    q\equiv e\pmod{\operatorname{lcm}(16M,3)},\qquad e=(-1/q)
$$
in Legendre notation. The number and relative sizes of the primes in $m$ are unrestricted. This is stride four, since $C_{8m}=\Phi_{2m}(\alpha^4,\beta^4)$ and $2m$ is squarefree. It uses the specific sampled coefficients $(\alpha^4+\beta^4,Q^4)$ arising here.

The main step rules out both signs of a square by forcing the *same* list of integer floors to have different parities. When $3\mid m$ we use [two slopes at level 24](twenty-four.md) instead. For real roots [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) already supplies a witness. Below assume $\Delta<0$.

![Two different slopes give equal floors at every position before 70.](aligned-slopes.svg)

## 1. Put the cutoff at the nearer end

More generally take $n=sv$, $v=2m$, $s\ge4$ even, every odd prime of $s$ dividing $m$. Suppose $C_n=\pm b^2$. Put $x=\arccos(|P|/(2\sqrt Q))/\pi$. The root ratio has infinite order since its trace $P^2/Q-2$ is nonintegral. Thus no endpoint ties arise. Let $L$ consist of integers $0<j<n/2$ prime to $n$, and $S$ of those with $j<nx$.

By the [two comparisons](mixed-reflection.md#2-where-the-prefix-ends), for every positive odd $r$ prime to $m$ we have modulo two
$$
 \sum_{j\in S}\lfloor rj/n\rfloor = J(r)
 :=\sum_{w\mid m}[1/4<\{wr^{-1}/n\}<3/4],
 \qquad \sum_{j\in S}(\lfloor rj/v\rfloor+\lfloor j/v\rfloor)=0 .
$$
The inverse is modulo $n$. Neither the finite bound on $m$ nor either test in §1 of that draft is used here.

We may replace $S$ by $\{n/2-j:j\in L\setminus S\}$. Here are the details.

* The lower summand is even under negation and periodic modulo $v$. It sums to zero on $L$ by pairing opposite units in each full block of length $v$.
* The upper sum on $L$ also vanishes. It is the sign bit of the product of $E_r(Z)=Z^{(1-r)/2}(1-Z^r)/(1-Z)$ over primitive roots of order $n$ up to inversion. Choose exponents $1\bmod4$. Their sum is zero modulo the odd part of $n$ by pairing opposite odd-part residues. Modulo the exact power $2^c$ dividing $n$, the sum of the residues $1\bmod4$ is $2^{c-2}(2^{c-1}-1)$, repeated a multiple of four times since the odd part has at least two primes. Thus the chosen roots have product one. Raising to $r$ permutes them or permutes their inverses. In the latter case the factors $1-Z^{-1}=-(1-Z)/Z$ give no sign since there are evenly many. The product is one.
* Reflection is multiplication by $A=n/2-1$ modulo $n$ on odd positions. The lower summand is unchanged since $v\mid n/2$. For the upper one, the identity $E_r(Z^A)=E_{Ar}(Z)/E_A(Z)$ gives target $J(Ar)+J(A)$. Since $A^{-1}=A$ modulo $n$, multiplying each odd argument by $A$ replaces its fraction $z$ by $1/2-z$ modulo one. This toggles the middle-half bit. A tie would require $n/4\mid wr^{-1}$, impossible since $n/4>m$. There are evenly many divisors and $J(1)=0$. Hence the target stays $J(r)$.

## 2. A restriction at every even stride

Assume $\gcd(s-1,m)=1$. We claim that either orientation of the prefix must contain some $j\ge v$. Put $d=s-1$ and choose a positive even $l$ with $1+lv\equiv0\bmod d$. The two slopes
$$
             r=(1+ln)/d,\qquad r'=(1+lv)/d
$$
are integers since $n\equiv v\bmod d$. They are odd units at their respective levels. At the top $r^{-1}=d\bmod n$, so $J(r)=1$. Indeed $md/n=(s-1)/(2s)$ is in the middle half, while for proper divisors $w$ we have $wd/n<1/6$.

If all selected $j$ are below $v$, then
$$
  \lfloor rj/n\rfloor=\lfloor lj/d\rfloor=\lfloor r'j/v\rfloor .
$$
Adding $j/(dn)$ or $j/(dv)$ to a multiple of $1/d$ cannot reach the next integer. The correction $\lfloor j/v\rfloor$ is also zero. The two sums must agree, contradicting their prescribed parities.

At $s=4$ the shorter prefix always has $j<n/4=v$. This excludes a signed square when $3\nmid m$. For example $m=35$ gives $v=70,n=280,l=2$ and slopes $187,47$. At larger strides this only excludes cutoffs near the ends.

## 3. What can still return?

At $s=4$, for $3\mid m$ apply the [level 24 argument](twenty-four.md) with cofactor $m/3$. Thus in either case, if no witness exists at $8m$, by [the order calculation](mixed-reflection.md#6-the-last-possible-old-prime) we must have $C_{8m}=\pm q b^2$. The [returning-prime argument](returning-eight.md) gives $8M\mid(q-e)/2$ (its first two paragraphs of §1 do not use $3\nmid m$). If $3\mid m$ this already implies $q\equiv e\bmod3$. Otherwise the remainder of that argument proves this last congruence. This proves the stated condition. No sufficiency for failure is asserted.

## Verification

[Lean](AlignedSlopes.lean) checks the exact floor identities and their contradiction for an arbitrary finite set given the two slope equations, bounds and prescribed parities. The arithmetic comparisons, choice of slopes, reflection and the returning prime are paper arguments. The [script](audit_aligned_slopes.py) checks actual floors and both orientations at sample conductors.

~~~sh
python3 audit_aligned_slopes.py
bash verify_aligned_slopes.sh | diff - aligned-slopes-lean.txt
~~~

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks. No priority claim is made.
