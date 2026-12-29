# Interval masks and simultaneous differences

**Mathematical draft.** The exact criterion below applies to an arbitrary set of representatives at any prime level. The calculation at the root 1 alone gives an inexpensive sufficient test with applications to [quadratic descent](tower.md).

## 1. A cyclic calculation

Let $p\ge5$ be prime, $N=(p-1)/2$, $h=2^{v_2(N)}$ and $g$ an odd lift of a primitive root. Use $G=\mathbb F_p^\times/\{\pm1\}$ and let $M$ be **any** subset of the representatives $1,\ldots,N$. Define
$$
 T_M(x,u)=\sum_{j\in M}\left(\left\lfloor\frac{jxu}p\right\rfloor-
                  \left\lfloor\frac{jx}p\right\rfloor\right)\pmod2
$$
for $x,u$ units with $u$ odd. It depends on $x$ only modulo $p$ up to sign, by reflection, and on $u$ modulo $2p$. Set $\Delta_t f(x)=f(tx)+f(x)$ over $\mathbb F_2$.

Write $b(x)$ for the parity of the least positive representative modulo $p$. For every integer $x$ prime to $p$, the sine sign bit is
$$ E_u(x)=b(ux)+b(x)=\lfloor ux/p\rfloor-\lfloor x/p\rfloor\bmod2.$$
Indeed $u$ is odd. This bit descends to $G$.

Encode a function on $G$ by $A_f(Z)=\sum_{i=0}^{N-1} f(g^i) Z^i$ in $\mathbb F_2[Z]/(Z^N-1)$, writing $M$ also for its indicator. Summing over representatives gives
$$
 A_{T_M(\cdot,g)}(Z)=A_M(Z^{-1}) A_{E_g}(Z).
$$
It suffices to test this one multiplier $u=g$ since $E_{g^k}(x)$ is the sum of the $k$ translates $E_g(g^j x)$, $0\le j<k$. Translation by $t=g^a$ multiplies the polynomial by $Z^{-a}$.

Thus with $C=A_M(Z^{-1}) A_{E_g}(Z)$ reduced to a polynomial and
$$
 W=(Z^N-1)/\gcd(Z^N-1,C)
$$
the exact test is
$$
 \Delta_{t_1}\cdots\Delta_{t_s}T_M(\cdot,u)=0\text{ for every }u
 \quad\Longleftrightarrow\quad
 W\mid\prod_i (1+Z^{a_i}).
$$
The omitted monomial factors are units. The single-period question reduces to the order of $Z$ modulo $W$ with order 1 by convention for $W=1$.

## 2. The part at 1

Write $\nu$ for multiplicity at 1, capped at $h$ for the length-$N$ ring, and at $2h$ for length $2N$. Set $w(t)=\gcd(2h,a)$ for $g^a=t$ in $\mathbb F_p^\times$. Equivalently, $w(t)$ is the largest power of two dividing $p-1$ for which $t$ is that power in the field. Then $\nu(1+Z^a)=\min(w(t),h)$ in the shorter ring. Changing $t$ to $-t$ does not affect the capped value.

On the **full** group, the length-$2N$ polynomial of $b$ has multiplicity $h-1$. Indeed $b(-x)=1+b(x)$, so multiplication by $1+Z^N$ gives the all-ones polynomial of multiplicity $2h-1$. The multiplier has multiplicity $h$. Passing from a function on $G$ to the corresponding function on the full group adds exactly $h$ to the multiplicity because it repeats the coefficients twice. In particular $A_{E_g}$ has multiplicity **zero**, since the full polynomial for $E_g$ is obtained from $b$ by a single difference by $g$.

Consequently
$$
 \nu(A_M)+\sum_i w(t_i)<h
$$
guarantees a nonzero response. If the sum on the left is **less than $h-1$**, the response is nonconstant, since the all-ones polynomial in the shorter ring has multiplicity $h-1$. The statistic $\nu(A_M)$ can be read from parities of counts of selected exponents modulo powers of two, by reducing modulo $Z^{2^j}-1=(Z+1)^{2^j}$ for $2^j\mid h$. In particular it is zero if $M$ has odd cardinality.

## 3. The quarter and the prime-power projection

For $M=\{j:p/4<j<p/2\}$ the indicator on the full group is $b(4x)+b(2x)$ by checking the four quarters. Hence if $w(2)\le h$ we have
$$ \nu(A_M)=w(2)-1. $$
When $w(2)>h$ the capped value is $h$. The sufficient bound for any number of differences becomes
$$ w(2)+\sum_i w(t_i)\le h. $$
For a nonconstant response one needs strict inequality in this sufficient test.

For example at 17 the values are $h=8$, $w(2)=2$. Six differences by quadratic nonresidues still allow a nonzero response. At seven such differences the entire response is zero, since here $Z^N-1=(Z+1)^8$.

The projection to the quotient of $G$ of order $h$ sums each function on the fibers of this quotient. It is reduction modulo $Z^h-1$ and therefore preserves all the multiplicities just used. The same holds for the correlation product. This is the part needed for the [infinite descent family](tower.md). The same binary multiplicity calculation, now used for a moving endpoint and a different group, appears in the [density-one argument](../sieve/density-one.md).
