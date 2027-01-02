# Every sign and correction at fixed prime support

[Ordinary square bound](repeat34.md) · [Effective box](finite-box.md) · [Source, Theorem 2.2](https://arxiv.org/pdf/1301.7168#page=4) · [Checks](repeat34.py)

## A bound independent of the multiplicities in Q

Take any $n=tr>30$ with $\operatorname{rad}(n)\mid t$ and $d=\varphi(t)/2\ge3$. Use admissible integer Lucas coefficients. Put $R=\operatorname{rad}(|Q|)$ and $s=1+\omega(R)$, counting the infinite place. Set
$$
 C(t,R)=(4ds)^{212d^4s}R^{20d^3}(5^d tR)^{50d^4}.
$$

**Paper theorem.** For $r\ge2$, if $r>2C(t,R)$, a primitive prime of odd valuation exists. This works simultaneously for every $P$ and every $Q$ supported on primes dividing $R$, with arbitrary exponents. Both signs, every correction and both types of roots are covered. The bound is much larger than the positive ordinary bound, but has a different dependence on the parameters.

More generally a failure for **any** $r\ge1$ implies
$$
         \log\max(V_r^2,|Q|^r)\le C(t,R).
$$
This gives a coefficient bound even at squarefree $n=t$. It becomes weak when $R$ is large.

## Proof

Write $F_t(X,Y)=\prod_i(X-s_iY)$ with $s_i$ the conjugates of $2+\zeta_t+\zeta_t^{-1}$. This is monic in $X$ with integer coefficients and distinct roots. The signed last layer at $n$ is $F_t(V_r^2,Q^r)$ by power substitution. At failure this equals $\epsilon g m^2$, $\epsilon=\pm1$, where $g$ is one or a prime dividing $t$.

Set $x=V_r^2/Q^r$. Factor $|Q|^{rd}=c w^2$ with $c$ positive squarefree dividing $R$. We have
$$
 F_t(x,1)=b y^2,\qquad
 b=\epsilon\,\operatorname{sign}(Q)^{rd}\,g c,\qquad
 y=m/(cw).
$$
Both $x,y$ lie in $\mathbb Z[1/R]$. Absorbing the denominator incorrectly into the right side without $c$ would miss odd $rd$ when $|Q|$ is nonsquare.

Apply [Bérczes, Evertse and Győry, *Effective results for hyper- and superelliptic equations over number fields*, Theorem 2.2, equation (2.6)](https://arxiv.org/abs/1301.7168). Their field is $\mathbb Q$ of degree and absolute discriminant one. Their polynomial degree is our $d$, and their finite product $Q_S$ equals $R$. Their joint logarithmic coefficient height is at most $\log(5^d tR)$ since all coefficients are integral, $\|F_t(X,1)\|_1\le5^d$ and $|b|\le tR$. Substitution gives $h(x)\le C(t,R)$. The fraction for $x$ is reduced since $V_r$ is prime to $Q$. Thus $h(x)=\log\max(V_r^2,|Q|^r)$ exactly. For $r\ge2$ the [elementary size estimate](repeat34.md) gives $h(x)\ge r\log 2>r/2$, as required.

## What this covers

Fix any finite nonempty set of allowed index primes and any finite set of allowed primes of $Q$. For a given exact index support, take $t=\operatorname{rad}(n)$ if $d\ge3$. Otherwise keep multiplying $t$ by one remaining prime from $n/t$ until the degree is at least three. Such a divisor exists since $n>30$ and each multiplication increases the degree by a factor of at least two. Only finitely many choices of $t$ result. Taking the maximum of $2tC(t,R)$ over all these choices and supports gives a computable cutoff, uniform in the multiplicities in both $n$ and $Q$ and in $P$. If $n$ is below the cutoff, the logarithmic height inequality still bounds the coefficients. Indeed $|Q|^r\le e^C$, and $|\alpha|^{2r}\le4e^C$ by the same size estimate. There is no use of ABC here.

These estimates are explicit but large. With base $t=7$ and $|Q|=1$ the bound certifies $r\ge2^{101144}$ by integer arithmetic. For the same base with $|Q|$ any power of two, $r\ge2^{201639}$ suffices. [The calculation](repeat34.py) uses the bit length of $2C$, rounding upward conservatively. This does not give a competitive threshold for general squarefree indices, and the earlier [absolute tail](height27.md) has the advantage that it requires no support restriction at all.

[Isolate34.height](Isolate34.lean) checks the last implication from height bounds to the original Lucas witness. The height theorem and its specialization are on paper.
