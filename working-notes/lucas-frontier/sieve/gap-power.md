# One height test for every length and both signs

Let $a,b$ be nonzero elements of a number field $K$ and put $z=b/a$. Compute the height $H$ in bits and the weight gap $\eta$ of $z$ **in this field** as in the [height theorem](gap-theorem.md). Then
$$
 H\eta^2\ge3
 \quad\Longrightarrow\quad
 \sum_{i=0}^{n-1}(\pm b^n)^i(a^n)^{n-1-i}
 \text{ is not a square in }K
$$
for every integer $n\ge2$ and both choices of sign. No primality or ordering of the two elements is needed in this statement.

![At equality H times the squared gap is three. The geometric polynomial allows at most 3(n−1) after substitution, whereas the actual value is 3n.](gap-power.svg)

## What the proof uses

The polynomial $G_n(X)=1+X+\cdots+X^{n-1}$ has degree $n-1$ and constant term one. Every root has modulus one and multiplicity one because $(X-1)G_n=X^n-1$, which is separable over $\mathbb C$. [GapGeometric.lean](GapGeometric.lean) proves these facts and applies the unit-circle height theorem.

At every place, replacing $z$ by $\pm z^n$ multiplies the logarithmic contribution by $n$. The relative weights stay fixed, and [GapPower.lean](GapPower.lean) verifies the support and minimum in the definition of the gap. If $G_n(\pm z^n)$ were a square, the height theorem would give
$$
 3n \le nH\eta^2\le3(n-1).
$$
This contradiction explains why equality in the hypothesis is allowed. [GapHomogeneous.lean](GapHomogeneous.lean) clears denominators by multiplying by the nonzero square $a^{n(n-1)}$. It also proves an integer version using the height and gap of $b/a$ in $\mathbb Q$.

## Higher powers need only a positive gap

[GapPrimePowers.lean](GapPrimePowers.lean) separates the length $n$ from the exponent $m$ in the substitution $\pm z^m$. The theorem `sumFactor_nonsquare` excludes a square of
$$
 S_{n,m}^{\pm}(a,b)=\sum_{i=0}^{n-1}(\pm b^m)^i(a^m)^{n-1-i}
$$
whenever $n\ge2$, $m\ge1$, $m(n-1)$ is even and $mH\eta^2>3(n-1)$. The parity condition makes the denominator a square. It is automatic for $m=n^{j+1}$ with $j\ge0$.

The parity condition cannot simply be dropped. Over $\mathbb Q$, take $n=2$, $m=1$, $a=4224$ and $b=1$. Only the real place is small for $z=1/4224$, so $H\eta^2=\tfrac14\log_2 4224>3$. Nevertheless $S^+_{2,1}=4225=65^2$. The normalized value $4225/4224$ is still a nonsquare. Clearing the denominator can change the square class.

In particular, `excess_power_nonsquare` proves that $n^jH\eta^2\ge3$ suffices for $S_{n,n^{j+1}}^{\pm}$. Now fix $a,b,K$ with positive height and positive gap. Since $n^j\ge2^j$, there is **one** $J$ such that the exclusion holds for every $n\ge2$, every $j\ge J$ and both signs. This is `uniform_exponents`. For every fixed $j\ge1$ the same explicit inequality also works for sufficiently large $n$. The threshold depends on the original height and gap. Nothing here forces the gap to be positive.

## A concrete example

Take $a=4096$, $b=1$ over $\mathbb Q$. The height of $1/4096$ is twelve bits. Only the real place has absolute value below one, so the only possible fractions of the small-place weight are zero and one. Hence $\eta=1/2$ and $H\eta^2=3$. For $n=3$ the two integers are $4096^6\pm4096^3+1$. The theorem applies with the same initial height calculation at every $n\ge2$. This rational height calculation is an illustration supplied on paper.

## Connection to Lucas indices

For an odd prime $p$, the two expressions at $n=p$, $m=p^{j+1}$ are the homogeneous cyclotomic factors $\Phi_{p^{j+2}}(a,b)$ and $\Phi_{2p^{j+2}}(a,b)$. The case $j=0$ gives $p^2$ and $2p^2$. For a Lucas sequence, $a,b$ denote the two roots of $X^2-PX+Q$. The number field may contain nonreal roots. A split carrying exactly half the small-place weight gives $\eta=0$, so the test can be silent even at very large height.

The checked conclusion is nonsquareness. Converting that into a *first* prime of odd valuation needs control of the primes already seen at smaller indices, the discriminant and any normalization. This file makes no claim for arbitrary $pq$ with $p\ne q$.

Run the [rebuild script](verify_gap_power.sh) from the sieve directory with all the height modules and the adjacent Lean project available.

```sh
bash verify_gap_power.sh | diff - gap-power.txt
```

See the [Lean output](gap-power.txt) and [type and axiom checks](GapPowerChecks.lean). The platform in the version banner may differ. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and formalization. No priority claim is made.
