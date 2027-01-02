# Comparing two orbits through degree five and seven

[Application to 827 and 941](genus-anchor.md) · [Earlier cubic comparison](cubic-transfer.md) · [Projected class test](orbit-descent.md) · [Previous rank gaps](index-census.md)

**Paper proof with reproducible finite certificates.** At each of these primes the ordinary unit test loses rank. The available projected test compares labels inside a large odd orbit. The task here is to compare two different orbits. We do that in a small cyclic field, without assuming its class number is odd or that cyclotomic units span its units modulo squares.

## 1. Reduction to one class

Take $n=p,2p$, $s=1,-1$ respectively, and assume no witness for an admissible pair. For $Q\equiv2\bmod4$ use [the trace reciprocity argument](trace-screen.md). The multipliers against 1 and their inverses are $(1,2,3)$ and $(1,414,276)$ at 827, and $(2,4,466)$ and $(471,706,418)$ at 941. [twoScreens](Anchor.lean) checks the inverses and both prefix scans, including the endpoints. The duplicated multiplier at 827 pads the three-bit test. [sound](TraceScreen.lean) gives nonvanishing at each cut.

Otherwise write $K=\mathbb Q(\zeta_p)^+$, $D=(p-1)/2$, $\sigma$ doubling and $G=\langle\sigma\rangle$ of order $D$. In both cases 2 generates the full group modulo $p$, so there is one dyadic place. Let $H=\langle\sigma^r\rangle$ of odd order $h$, $M=K^H$. We seek comparison on $I=H\cup kH$. Let $F$ be the unique degree-$d$ subfield of $M$.

| $p$ | $D$ | $r$ | $h$ | $k$ | $d$ | projected rank | genus of orbit curve |
|---:|---:|---:|---:|---:|---:|---:|---:|
|827|413|7|59|2|7|406|58|
|941|470|10|47|32|5|460|46|

Use $\eta_i=\zeta_p^i+\zeta_p^{-i}$, $z=s(P^2/Q-2)$ and the normalization
$$
 B_i=sQ(z-\eta_i),\qquad
 U_i=\frac{B_i}{\delta\lambda_i (-(2-\eta_i))^e}.
$$
Here $e$ is the parity of the valuation of $B_i$ at the unique prime above $p$. For $4\mid Q$ take $\delta=\lambda_i=1$. For even $P$ take $\lambda_i=1$ and the sign $\delta\equiv-sQ\bmod4$. For odd $P,Q$ take $\delta=-1$ and $\lambda_i=1+c'\eta_i$ with $c'=\pm1$ congruent to $sQ\bmod4$.

The valuation and mod-four calculation of [individual collapse §2](individual-collapse.md) gives even finite valuations and zero dyadic digit for $U_i$. We use only that calculation, **without** its full signature hypothesis or its conclusion of squareness. The conjugate ratio $U_i/U_{ij}$ for $j\in H$ has trivial $H$-norm. By [the relative test](orbit-descent.md) and the ranks $D-r$ checked in [both local calculations](genus-anchor.md), it is square in $K$. In particular $v=N_{K/M}U_1$ represents the square class of $U_1$ in $K$, since $h$ is odd.

Define
$$
 w=v/\sigma v\quad(p=827),\qquad w=N_{M/F}v=v\,\sigma^5v\quad(p=941).
$$
Both lie in $F$, have even finite valuations there, and represent $U_1/U_k$ in $K$ modulo squares. We will prove $w$ square in $F$.

## 2. A finite set of places detecting the class

Take the first 27 primes $\ell\equiv1\bmod827$ or the first 29 primes $\ell\equiv1\bmod941$ as appropriate. The [lists](period-units.txt) contain primes larger than 500, split completely in $K$. At a place above each $\ell$, write $t_i$ for the reduction of $\eta_i$. For $x\in\mathbb P^1(\mathbb F_\ell)$ inspect the lists
$$
 x-t_i,\qquad (x-t_i)(c-t_i)\quad(c=1,-1)
$$
where the first factor is replaced by 1 at infinity. In the first list we mean just this first factor. Keep $x$ when the nonzero entries have a common quadratic character **separately on each coset of $H$**. Zeros may be ignored.

For every prime in the lists, the first test keeps exactly $2,-2,\infty$ and each other test keeps just $c$. At every survivor there are no zeros and the character agrees **across all cosets**. These assertions are checked by [bitsets](period-units.py) and again by [direct enumeration](audit-period.py). Changing the place permutes the cosets and entries, so one ordering suffices.

Indeed the class of $2-\eta_i$ is independent of $i$, and $\lambda_i$ in the odd case is a constant times $c-\eta_i$ with $c=-c'$. Thus the within-coset comparisons in §1 require the first test for even $PQ$ and the test at $c$ otherwise. If $\ell\mid Q$ the $B_i$ are equal nonzero residues, giving precisely the infinity rule. For finite $z$ the multiplier $sQ$ is a unit. At survivors every $U_i$ is a unit and all characters agree. Consequently $w$ has trivial residue character at every place above the auxiliary primes, by its expression as a quotient or product of two equal-length products.

## 3. Controlling the class group after inverting small primes

Let $T$ consist of **all** places of $F$ above split rational primes $q\le500$. The conductor-discriminant formula gives $\operatorname{disc} F=p^{d-1}$ since the $d-1$ nontrivial characters all have conductor $p$. The totally real Minkowski bound is
$$
 B=\left\lfloor d!\,p^{(d-1)/2}/d^d\right\rfloor .
$$
The unique place over $p$ is principal by the norm of $1-\zeta_p$ from the full cyclotomic field. Every other prime either splits completely or is inert since $d$ is prime. Inert primes are principal. Splitting is equivalent to $q^{(p-1)/d}=1\bmod p$.

| $p$ | $B$ | Split rational primes through $B$ | Through 500 | Strict reductions |
|---:|---:|---:|---:|---:|
|827|3,461,471|35,375|17|35,358|
|941|34,002|709|19|690|

For each split $500<q\le B$ the certificate supplies an algebraic integer $x$ with $|N_{F/\mathbb Q}x|=q a$, where $a$ has only prime factors strictly below $q$. Exactly one prime over $q$ therefore occurs, with multiplicity one. Conjugation gives the same reduction at every prime above $q$. Induction and Minkowski imply that $T$ generates the class group. This proves that the ring of $T$-integers has trivial class group.

The vectors specify $x$ in the periods
$$
 \theta_i=\sum_{j\equiv i\bmod d,\ 0\le j<p-1}\zeta_p^{2^j}.
$$
They are a rational basis by the unique relation among the $p$ powers of $\zeta_p$. No integral basis assertion is required. [The search](period-search.cpp) uses approximate lengths and norms only to find vectors. [The verifier](period-proof.py) recomputes the period multiplication table by addition of exponents and the absolute norm by an exact determinant. Its strict cofactor test divides out only primes below $q$ until the residue is smaller than $q$. It also checks complete coverage. [A second verifier](audit-descent.py) enumerates split primes by $d$th powers, computes norms as products of conjugates modulo splitting primes, reconstructs by Chinese remaindering and factors the cofactors. The norm bound is $((p-1)\max_i |x_i|)^d$ by the triangle inequality. The search is shared. Neither verifier relies on the numerical estimates.

## 4. Detecting all remaining classes

Since $w$ has even valuations it is a $T$-unit modulo squares, by taking a generator of its half ideal outside $T$. Put $E=\mathcal O_{F,T}^\times/(\mathcal O_{F,T}^\times)^2$, an injective subgroup of $F^\times/F^{\times2}$. Write $b$ for the number of split rational primes through 500. The $T$-unit theorem gives dimension $d(1+b)$. Under the cyclic group of degree $d$ the fixed part has dimension $1+b$. Indeed an invariant class is represented by its rational norm by odd averaging, hence by a sign and powers of those $b$ primes. These classes remain independent by odd degree. The kernel of averaging therefore has dimension $(d-1)(1+b)$.

The residue-character map to **all** the places in §2 is equivariant. On the kernel of averaging it has full rank, as follows.

| $p$ | Period vectors | Required dimension | Computed binary rank |
|---:|---:|---:|---:|
|827|19|108|108|
|941|20|80|80|

For each supplied vector $x$, its nonzero absolute norm has prime factors only through 500 or equal to $p$. Thus $x/\sigma x$ is a $T$-unit, since inert and ramified places are fixed. It belongs to the kernel by telescoping. Evaluate it and its shifts at the $d$ conjugate embeddings at each auxiliary prime by substituting a primitive $p$th root in the residue field. [The first verifier](period-units.py) eliminates character vectors. [The second](audit-period.py) recomputes their norms by modular products and eliminates the transpose using a different root choice. Full rank gives injectivity on this entire component.

As $w$ is invisible at all these places, equivariance and injectivity show that its class is fixed. Its rational norm has even valuations everywhere finite, so its class is $1$ or $-1$. There is a prime $3\bmod4$ in each auxiliary list, excluding $-1$. Odd averaging now gives $w\in F^{\times2}$.

This proves the missing comparison. All $U_i$ on $I$ have a common square class. Equivalently the $B_i/\lambda_i$ there have square ratios since $(2-\eta_i)/(2-\eta_j)$ is square. For $c=\pm2$ the $c-\eta_i$ also have square ratios, and at the odd center $c=-c'$ they are proportional to $\lambda_i$. This gives exactly the input factors in [the geometric proof](genus-anchor.md).

## Reproduction

Use Python 3.10+, SymPy and a C++17 compiler, with assertions enabled. Run in this directory.

~~~sh
g++ -O3 -std=c++17 period-search.cpp -o /tmp/period-search
python3 -B period-proof.py
python3 -B audit-descent.py
python3 -B period-units.py
python3 -B audit-period.py
python3 -B wide-local.py
python3 -B audit-wide-local.py
~~~

[First ideal check](period-proof.txt) · [Second ideal check](audit-descent.txt) · [First unit check](period-units.txt) · [Second unit check](audit-period.txt). To check the Lean portion use the same Lean 4.34.1 environment as [TraceScreen](TraceScreen.lean), with its compiled dependencies and the current output directory on the Lean path, then run `lean -o Anchor.olean Anchor.lean` and `leanchecker -v Anchor`. The Lean portion does not verify the number-field computation or the geometric argument.
