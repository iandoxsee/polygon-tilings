# Five ratios at the original level

A uniform sufficient condition for the [single missing multiplier problem](scaling.md). This is a partial theorem. It also gives a local obstruction for other systems of simultaneous differences, via §3. It does not exclude all large exceptional supports.

## 1. A test at any fixed multiplier

For odd $m>1$ put
$$
 T_m(x,u)=\sum_{m/4<j<m/2,\ (j,m)=1}
 \big(\lfloor jxu/m\rfloor-\lfloor jx/m\rfloor\big)\pmod2,
 \qquad \delta_s G(x)=G(sx)+G(x),
$$
where $x$ is arbitrary and $u$ is a positive odd unit modulo $m$. Set $d=\operatorname{rad}(m)$.

Let $c$ be any positive integer prime to $m$, and $p\ge7$ a prime dividing $d$. Define
$$
 E=\operatorname{lcm}_{r\mid d/p}\operatorname{ord}_r(c^2),\qquad
 H=\langle c^{2E}\rangle\subset\mathbb F_p^\times,\qquad
 h=[\mathbb F_p^\times:H].
$$
Here $r$ ranges over primes and the empty lcm is one. Thus $h$ is even. The five ordered arguments are
$$
 R(x)=\left(x,2x+1,\frac{x}{2x+1},x+1,\frac{2x+1}{x+1}\right).
$$

**Theorem.** The test $\delta_2\delta_cT_m(x,u)$ is nonzero for some $x,u$ if the following binary span condition holds at any such $p$.

* Label the classes modulo $H$ by $\lambda\colon\mathbb F_p^\times\to\mathbb Z/h$ using any generator. For each $a\in\mathbb F_p\setminus\{0,-1,-1/2\}$ make a row of five blocks of length $h$, with a single 1 in block $i$ at position $\lambda(R_i(a))$. Require the span to contain $e_k+e_{k+2}$ in the first block alone for $0\le k<h-2$. At $h=2$ this is vacuous.

A sufficient numerical condition is
$$
                    p-3>h^3(2\sqrt p+3).                         \tag{1}
$$

The [checker](check_five_ratios.py) verifies the identities at small primes and products, and counts passing supports. The right column uses two distinct odd primes through 500, excluding $c$ in each column.

| $c$ | Prime through 2000, out of 301 | Two primes, out of 4278 |
|---:|---:|---:|
| 3 | 297 | 4161 |
| 5 | 294 | 4136 |
| 7 | 295 | 4128 |
| 11 | 295 | 4149 |
| 13 | 295 | 4140 |
| 17 | 294 | 4142 |
| 19 | 294 | 4135 |
| 23 | 294 | 4130 |
| 29 | 292 | 4134 |
| 31 | 293 | 4169 |
| 37 | 293 | 4138 |

These are counts under this sufficient criterion only. The stronger results at [3](q3.md) and [5](affine5.md) already show that failure of the criterion need not reflect failure of the sign test.

## 2. A short relation at level $d$

For now let $d$ have at least two prime factors. Write $F(x)=j_d(a,b)$ on the product of the projective lines at the primes of $d$, with $x$ the projective coordinates of $a/b$. Use the centered half difference
$$
 j_d(a,b)=-\tfrac12\sum_{v\mid d}\mu(d/v)v\sum_{i\bmod v}
 A(ai/v)A(bi/v+1/2)\pmod 2,
$$
where $A(t)=\{t\}-1/2$ off the integers and zero on them. For a primitive pair this is integral at two. We use the formulas of [the centered argument](semiprime-proof.md) and [Mixed digits §§2–4](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/mixed-digit.md). In particular $J(x)=F(x)+F(2x)$ has nonzero full mixed additive difference on the affine product. This modular input rules out independence of any one prime coordinate. The two-prime floor calculation extends by the same inclusion-exclusion. Integrality for arbitrary composite squarefree $d$ is checked in [the distribution argument](distribution.md).

With $U(x)=x/(x+1)$, the swap and four-term identities give
$$
 J(x)=J(1/x),\qquad J(x+1)=F(x)+F(Ux).
$$
The identity $U(2x)=2U^2x$ gives the promised relation
$$
                 \sum_{i=1}^5 J(R_i(x))=0.                     \tag{2}
$$
Indeed the first three terms telescope along $x,2x,U(2x),U^2x$, the final two along $x,Ux,U^2x$. This works at every projective input. Every matrix in $R$ has determinant a unit at every odd prime.

On affine inputs the centered comparison reads
$$
                 J(ua)+J(a)=\delta_2 T_d(2a,u).                 \tag{3}
$$
At infinite slots one can move each infinity to zero and multiply the other slots by the prime at that infinity. This is the factor move in [Mixed digits §2](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/mixed-digit.md).

### Prime level

For $d=p$ we need just (2) on the generic set in §1, (3) on units, and inversion. Define, for $a\ne0$ modulo $p$,
$$
 I(a)=-\sum_{0<i<p/2}i A(ai/p),\qquad J(a)=I(2a)-I(a)\pmod2 .
$$
The half-integral parts of $I$ are the same for every unit, so all differences are legitimate. The individual floor comparison of [the semiprime proof, §2](semiprime-proof.md) gives (3). Swap on the raw half difference gives $I(1/a)=-I(2a)$, hence inversion for $J$. For $x,x+1$ nonzero one has the rational identity
$$
 I(2(x+1))-I(x+1)=I(x)-I(Ux).
$$
Indeed apply the Bernoulli product identity of that proof to the arguments $(x+1)t+1/2,t+1/2$. The three Bernoulli corrections vanish after the Möbius bracket because $x+1,1,x$ are units. On the left expand the first shifted sawtooth as $A(2s)-A(s)$, keeping the minus sign before reduction. Thus the same telescope proves (2) at generic $x$, where all five inputs and all intermediate arguments are units.

Finally $J$ cannot be constant on units. Otherwise (3) gives $\delta_2 T_p=0$ everywhere, including zero, so also $\delta_2\delta_3 T_p=0$. This contradicts [the theorem at 3](q3.md) for $p\ge7$. Its auxiliary level $3p$ is composite. No prime-level mixed nonvanishing or integrality of the separate values $I(a)$ has been assumed.

## 3. A criterion for general spaces of functions

Let $p\ge7$ divide $d$, and write the remaining projective coordinates as $z$. At prime level $z$ is the empty tuple. Let $V$ be a binary vector space of functions on $\mathbb F_p^\times$. Write $b$ for the nonsquare bit. Suppose $V$ has the following property:
$$
 \left.
 \begin{array}{c}
 v_i\in V\ (1\le i\le5),\\
 \sum_i v_i(R_i(a))=0\quad(a\ne0,-1,-1/2)
 \end{array}
 \right\}
 \quad\Longrightarrow\quad v_1\in\operatorname{span}\{1,b\}.    \tag{4}
$$
Then **it is impossible that all functions $a\mapsto J(a,z)$ belong to $V$**.

Indeed (2) for fixed other inputs $z$ uses the functions $v_i(a)=J(a,R_i(z))$. Thus (4) would give
$$
                      J(a,z)=M(z)+b(a)L(z)                      \tag{5}
$$
on units at $p$. Inversion shows $M(1/z)=M(z)$ and $L(1/z)=L(z)$.

The triples $(b(a),b(2a+1),b(a+1))$ at generic $a$ affinely span the binary cube. Otherwise the quadratic character of a nonempty product of these three distinct linear forms would be constant there. Weil gives $p-3\le 2\sqrt p+3$, impossible for $p\ge17$. At $7,11,13$ the following subsets of triples suffice, respectively:
$$
 \{010,011,101,001\},\quad
 \{000,100,010,001\},\quad
 \{010,011,100,110\}.
$$
Substituting (5) in (2) gives an affine linear polynomial in the three bits, so we may vary them freely. Varying the first alone, then varying all three together, gives
$$
 L(z)=L(z/(2z+1)),\qquad L(z)+L(2z+1)+L(z+1)=0.
$$
By inversion the first identity gives invariance under translation by 2, hence by 1 since all remaining characteristics are odd. The second now kills $L$ everywhere. This proves the contradiction at prime level.

At composite levels put $B_0(z)=J(0,z)+M(z)$ and $B_\infty(z)=J(\infty,z)+M(z)$. By inversion $B_0(z)=B_\infty(1/z)$. Compare (2) at a generic $p$ input with the input zero. Only blocks 1 and 3 go to zero and the rest stay units. At infinity blocks 1, 2 and 4 go to infinity, and blocks 3 and 5 become $1/2$ and $2$. Thus
$$
 B_0(z)=B_0(z/(2z+1)),\qquad
 B_\infty(z)+B_\infty(2z+1)+B_\infty(z+1)=0.
$$
The first identity gives invariance of $B_\infty$ under translation by 2 and the second gives $B_\infty=0$ as before. Hence $B_0=0$ as well. This makes $J$ independent of the $p$ coordinate, contradicting §2.

## 4. Application to a single multiplier

Suppose $\delta_2\delta_c T_m$ vanishes identically. Taking $x=(m/d)y$ proves the same at $d$. Indeed the unit restriction is unchanged and the periodic even summand folds onto the original quarter as in [the argument at 3, §5](q3.md). By (3),
$$
                         J(cx)+J(x)=D(S(x)),
$$
where $S$ records the slots at zero or infinity. For finite entries this follows by transitivity of units at fixed gcd, and globally it follows by the factor move. At prime level use this only on units. Applying the same equality at $cx$ shows $J(c^2x)=J(x)$. Consequently all the sections in §3 belong to the space $V$ of functions constant on $H$-cosets by iterating $E$ times.

For this $V$ the span test in §1 implies (4). Pair the five label functions with the rows to get zero. The stated vectors give $v_1(k)=v_1(k+2)$ in label notation, hence $v_1$ depends only on parity, which is $b$. The contradiction in §3 proves the theorem.

Finally, (1) ensures every triple of labels of $a,2a+1,a+1$ occurs. Expand the three coset indicators in multiplicative characters of order dividing $h$. The trivial term gives $p-3$ before division by $h^3$. Every other sum has magnitude at most $2\sqrt p+3$ by the Weil bound for a product of the three linear forms with exponents modulo $h$, at least one nonzero. The extra 3 covers the deleted points. For arbitrary three labels $s,t,w$ the five blocks have labels $(s,t,s-t,w,t-w)$. Add the four rows obtained by independently increasing $s$ and $t$ by one. Only block 3 survives, with labels $s-t-1,s-t+1$. To isolate block 1 instead, independently change the triple by $(1,0,0)$ and by $(1,1,1)$ and sum those four rows. Only block 1 survives, with labels $s,s+2$, as required.
