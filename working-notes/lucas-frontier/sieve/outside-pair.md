# Two sign columns let the coefficient radical lie outside the index field

**Proof draft for review.** Ian Doxsee used Astra 6.3 extensively. [Lean](OutsidePair.lean) verifies the final linear implication given its inputs. The number theory below is a written argument. [Python](audit_outside.py) checks seven certificates and examples. No priority claim is intended.

A witness is a prime outside $\Delta=P^2-4Q$ that divides $U_n$ to odd order and divides no earlier positive term, where $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Consider $Q=92$. The [internal comparison](internal-pair.md) needs indices twice an odd multiple of 23. Here we obtain **index 29 for every $P$ coprime to 92**, and many odd multiples of 29 missing the prime 23. This includes both real and nonreal characteristic roots.

The obstacle to enlarging the field is that the same binary reading repeated an even number of times becomes zero. We instead take a test unit in the larger field. Its signs split into two columns. A single weighting kills both columns while retaining the binary reading.

![Two vanishing weighted columns and a surviving bit at 29](outside-pair.svg)

## Scope

Take coprime integers $P,Q$, $Q=4c$ with $c$ odd of either sign. Write
$$
 W=P^2\ (c>0),\qquad W=\Delta\ (c<0),\qquad D=\text{squarefree part of }|cW|.
$$
Here the squarefree part keeps exactly primes of odd exponent. Take $n=N$ or $2N$, with $N=dm$ odd, $d\ge9$, $m$ squarefree and coprime to $d$. Set $s=1$ or $-1$ respectively, $R=D/\gcd(D,N)$, $f=dR$. Use test A if $sc\equiv1\bmod4$, test B otherwise. We give the tests below.

**Claim.** If the test passes, a failure requires the largest prime $q$ of $N$ to divide $m$ and occur to odd exponent in $C_n=\Phi_n(\alpha,\beta)$, the homogeneous cyclotomic factor for the characteristic roots. In particular $n/q$ must divide $q-1$ or $q+1$, and must be the first index of $q$. Thus every passing row works unconditionally at $m=1$. The number and sizes of the extra primes are unrestricted subject to the conditions above. The test does not treat arbitrary repeated factors in $m$.

Here are certificates. Use $Z=X\bmod(X^3+X+1)$ over $\mathbb F_2$, $\chi(x)=Z^{e\log_b(x\bmod d)}$. The bases generate the units. For $c>0$ each row can be realized by $c=R$, taking the indicated parity from the test rule. Both columns read zero. The last column encodes the remaining reading in the basis $1,Z,Z^2$ with place values $1,2,4$.

| Test | $d$ | $R$ | $b$ | $e$ | Reading |
|---|---:|---:|---:|---:|---:|
| A |113|17|3|1|1|
| A |659|13|2|−1|5|
| A |1429|5|6|−1|4|
| B |29|23|2|1|2|
| B |113|23|3|1|5|
| B |113|31|3|1|1|
| B |7211|1|2|1|7|

For example all $Q=92u^2$ with odd $u$ give the fourth row at $n=29m$ with $23\nmid m$. Even the return condition disappears when $q\mid d$ or $n/q>q+1$. At $m=31\cdot37$, $n/q=899$. For a negative example, $(P,Q)=(1,-4)$ gives $W=17$, $R=17$ at $N=113$ and the first row proves a witness at $n=226$. For fixed coefficients, the potential returns here give at most one index per prime $q$, hence $O(X/\log X)$ indices up to $X$. This alone gives no eventual cutoff.

## The finite test

Write $G=(\mathbb Z/d)^\times/\{\pm1\}$. Use a nontrivial character $\chi$ of $G$ in a finite field of characteristic two, of exact conductor $d$. Let $L$ be the units modulo $f$ folded by sign in A, the full units in B. Let $\pi:L\to G$ be reduction. Use a quadratic character $\rho(x)=(x/R)\psi(x\bmod d)$ by Jacobi symbol, with the first factor 1 for $R=1$. Choose $\psi$ of order dividing two so that $\rho(-1)=+1$ in A and $-1$ in B. Require $(\pi,\rho)$ onto. These choices are part of the test. In the table $\psi$ is trivial except in the last row, where it is the Legendre symbol at $d$.

In A require $3\nmid f$ and take representatives $0<x<f/2$. In B take $0<x<f$. Form the sign bit
$$
 S(x)=
 \begin{cases}
 [3x>f]&\text{A},\\
 x+\lfloor1/4+2x/f\rfloor-\lfloor1/4+x/f\rfloor\bmod2&\text{B}.
 \end{cases}
$$
Let $c_f(y)=\sum_{a\in(\mathbb Z/f)^\times}\zeta_f^{ay}$ denote the integer Ramanujan sum. For $g\in G$ lift to any unit $v$ modulo $f$ above $g$. Define modulo two
$$
 T(g)=\begin{cases}
 \displaystyle\sum_{f/3<x<f/2}\big(c_f(2R+3vx)+c_f(2R-3vx)\big)&\text{A},\\
 \displaystyle\sum_{k=0}^{(f-3)/2} c_f(R+(8k+6)v)&\text{B}.
 \end{cases}
$$
Include **all integers** in these ranges. The trace proof below shows lift independence. The test is
$$
 \sum_{x\in L,\ \rho(x)=\pm1}\chi(\pi x) S(x)=0
 \quad\text{separately for both signs},\qquad
 \sum_{g\in G}\chi(g)T(g)\ne0.
$$

## 1. Where the two columns come from

Set $M=NR=fm$, $z=\zeta_N$, $t=\zeta_f$, with compatible roots. Work in the maximal real subfield of $\mathbb Q(\zeta_M)$ in A or $\mathbb Q(i,\zeta_M)$ in B. In B label automorphisms by their representatives fixing $i$. Write $\epsilon=s\,\mathrm{sign}(c)$ and
$$
 \lambda=\sqrt{sc/W},\qquad A=1+2\lambda(z+\epsilon z^{-1}),\qquad
 B=P^2-2Q-sQ(z^2+z^{-2})=WA(2-A).
$$
Letters A and B in formulas denote elements. Since $W\equiv1\bmod4$, the quadratic Gauss sum places $\lambda$ in the odd cyclotomic field in test A and $\lambda/i$ there in test B. Conjugation on $\lambda$ gives sign $\epsilon$, so $A$ is real. The ratio of characteristic roots is nontorsion by its nonintegral rational trace $P^2/Q-2$.

Suppose there is no witness and the stated return does not occur. We may choose an automorphism $h$ with $\chi(\pi h)\ne1$ such that $hA/A$ has even valuations at all odd places. Here and below $\pi$ on the large field means restriction followed by $\pi$.

* As in [internal pair, §1](internal-pair.md), the norm of $B$ in the original real field at $N$ is $C_n$. At most one place over each norm prime occurs and its degree is one. Indeed the prime misses $Q$ and the reduction of the integral generator $z^2+z^{-2}$ is prescribed. Away from $n$, reduced order $n$ gives a first divisor with the same valuation as in $U_n$, hence even. Among odd primes of $n$ only $q$ can occur by the order test. If $q\mid m$, the reduced order is $n/q>2$, giving the rank and divisibility assertions. Under our supposition its valuation is even. Extension preserves even valuations.
* Off $W$, $A$ and $2-A$ are integral locally and cannot both vanish at an odd place. Above an odd prime of $W$, the term $z+\epsilon z^{-1}$ is a unit except possibly at $N=q^a$ with $\epsilon=-1$ over $q$. In this exception the term has valuation one in the full original field while $W$ has valuation at least $\varphi(N)>2$. Thus in all cases over $W$, $A$ has negative valuation constant above each rational prime. Here $\gcd(W,c)=1$.
* If $q\mid d$, choose $h$ in inertia at $q$ nontrivial under $\chi$. Such a lift exists by exact conductor and CRT, using multipliers equal to one away from $q$. Inertia fixes every place above $q$ by abelianity. Otherwise any lift nontrivial under $\chi$ works.

Use the real unit $U=1+t+t^{-1}$ in A and $U=t^{-1/2}(1-it^2)/(1-it)$ in B, where $1/2$ is modulo $f$. The first is a sine quotient, the second is real by inversion and its binomials are units since their orders are $4f$. Their sign bits are $S(x)$ above, by taking the sines of the half angles. In B the representative $(f+1)/2$ contributes $(-1)^x$.

Let $H=\ker(\pi,\rho)$ in $L$. It lifts to a subgroup of the large field fixing $A$. Indeed for $x\in H$ write $x\equiv a\bmod d$, $a=\pm1$. Lift by imposing $a\bmod N$ and keeping the given residue modulo $R$. Compared with the constant multiplier $a$ on the odd field, the change in the radical is $(x/R)(a/R)$, since just the external primes change. Here $(x/R)$ records the action on the external prime Gauss sums, with the signed factors chosen to have odd conductor. In A the total action on $A-1$ is this sign, equal to $\rho(x)$ since $\psi(-1)=(-1/R)$. In B the constant odd multiplier $-1$ fixes $i$ and acts on $A-1$ by $-1$, since $\lambda/i$ has conjugation sign $-\epsilon$. The total sign is therefore $a(x/R)(a/R)=\rho(x)$ there too. These lifts respect products and in A are independent of representative.

For each $g$ choose a lift $v$ with $\rho(v)=+1$. Pair $hA/A$ with $vU$ by quadratic Hilbert reciprocity. All odd bits vanish. In the sum over real embeddings, group by orbits of the lifted $H$. The sign of the quotient is constant on each orbit by commutativity. The signs of $vU$ over that orbit sum to one column summed over the fiber at $g_0g$, for some $g_0$ and some fixed column depending only on the orbit. Thus weighting by $\chi(g)$ kills each orbit by the test. This is why summing both columns together would be insufficient.

## 2. The reading at two

We compute the total bit for the conjugate of $A$ with multiplier $j$ on $z$, against $vU$. Quotients add the two readings. In A the unramified digit of that conjugate is $\eta_{N,j}$, with $\eta_{l,b}=\zeta_l^b+\zeta_l^{-b}$, because the odd-field radical reduces to 1. By [the sine-unit calculation](one-sided-dyadic.md) the digit of $vU$ is $\sum_{f/3<x<f/2}\eta_{f,3vx/2}$. Take the trace of the product modulo two. Tracing first to the real field at $f$ replaces $\eta_{N,j}$ by $\mu(m)\eta_{d,j/m}$ by CRT, where division is modular. The trace of $\eta_{f,k}$ is $c_f(k)$. Multiplying indices by two preserves these traces. Since $\mu(m)$ is odd this gives the A formula with $R$ replaced in the first argument term by $Rj/m$.

In B first pass by norm compatibility to the full field. Modulo four at two, $A$ is the relative norm of $1+2\lambda z$. The omitted term is a multiple of four and does not affect pairing with units. At a conjugate $\lambda$ reduces to $i$ modulo two since the odd-field factor reduces to 1. The [local calculation at $e=2$](split-four.md) therefore gives the trace in the **full odd field** of the coefficient of $i$ in
$$
 i z^j\left(\frac{i t^v}{1+i t^v}+\frac{i t^{2v}}{1+i t^{2v}}\right)
 \quad\bmod 2,\qquad i^2=1.
$$
This is $z^j X/(1+X^2)$ with $X=t^{2v}$. In the residue ring
$$
 X/(1+X^2)=X^3\sum_{k=0}^{(f-3)/2}X^{4k}
$$
by the geometric sum and $X^f=1$. Tracing $z^j$ down gives $\mu(m)\zeta_d^{j/m}$, yielding the B formula with $Rj/m$ in place of $R$.

In both computations the test factor in the trace is invariant under inversion. Changing $v$ by a multiplier trivial modulo $d$ preserves the trace by conjugating both inputs. These facts give lift independence and identify the reading as $T(gm/j)$. Here $j$ is a unit at level $M$, and $m/j$ inside $G$ is taken modulo $d$. The factor $m$ need only be invertible modulo $f$.

Consequently the weighted bit for $hA/A$ is
$$
 \chi(m)^{-1}(\chi(\pi h)-1)\sum_{g\in G}\chi(g)T(g)\ne0.
$$
Reciprocity requires zero. This proves the claim. The [Lean lemma](OutsidePair.lean) checks this last contradiction for arbitrary finite commutative groups and arbitrary real-orbit weights given the translated rows. It does not formalize Hilbert reciprocity or the field calculations.

## Checks and limitation

Run the companion script with Python 3.9+. It checks both columns and the trace, with a direct second count for $f<2100$. Separately it strips from $|U_n|$ all factors shared with $\Delta$ or a term at a maximal proper divisor of $n$, then tests the remainder for nonsquareness in 280 cases, five with negative $Q$. No argument here ensures that a passing divisor $d$ exists for a given input, or disposes of the possible return outside $d$.
