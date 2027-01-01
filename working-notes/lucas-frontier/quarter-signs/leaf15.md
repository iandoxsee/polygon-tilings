# An isolated pole in the common test at 15

Research proof for review. This is a sufficient condition for the [two remaining index classes](q15.md). It requires only the base test.

Write $m>1$ for the odd part, coprime to 15, $d=\operatorname{rad}(m)$, and choose a prime $p\mid d$. Put
$$
 E=\operatorname{lcm}_{q\mid d,\ q\ne p}\operatorname{ord}_q(4),\qquad
 H=\langle4^E\rangle\subset\mathbb F_p^\times,\quad h=[\mathbb F_p^\times:H]
$$
with empty lcm one. The span test in §2 at $(p,h)$ suffices for $\delta_2\delta_3\delta_5 T_m$ to be nonzero somewhere.

For example take **71 dividing $m$**, with every other prime $q$ of $m$ satisfying $\gcd(q-1,35)=1$. Then $\operatorname{ord}_{71}(4)=35$ and $h=2$. The test passes. This proves the witness statement in [the arithmetic transfer](q15-arithmetic.md) for such odd parts and every power of two. It includes products of 71 with any selection of
$$
 569,853,1279,1847,2273,2557,2699,5113,7243,7669,8237,8663,\ldots
$$
and arbitrary positive powers of all selected primes. Each listed prime is $1\bmod71$. Any one of them makes the ordinary projection onto 71 identically zero. Dirichlet's theorem gives infinitely many choices, e.g. primes $1\bmod71$ and $2\bmod35$.

## 1. The identity

Reduce to $d$ by folding. Assume the triple test vanishes. Use [the conductor-eight setup, §1](q15-eight.md) **only through the first condition**. On the projective product at $d$ take $f(x)=F(x,0,0)$ at auxiliary level $15d$. Put $S(x)=\{q:x_q=0\text{ or }\infty\}$. Then
$$
 f(x)=f(-x)=f(30/x)=f(4x),\qquad f(x)+f(2x)=D(S(x)).
$$
For $d>7$ the affine restriction of $f$ cannot be a sum of functions each ignoring a prime, by [the zero-slice lemma, §§1–3](q15-odd.md), which uses the project's Mixed digits proof.

Add the 100 substitutions in [the certificate](leaf15.txt) with the numbering and reduction rules of [the conductor-eight argument, §2](q15-eight.md). **No row 0 occurs.** The only inputs are the four-term, symmetry, infinity and factor-move identities and the preceding display. [The checker](check_leaf15.py) checks the determinants and the exact binary sum using [the symbolic reducer](check_q15_eight.py). The result is
$$
 f(15/(x-2))+D(S(x-2))+D(S((x-2)/x))+R(x)=0.                 \tag{1}
$$
Here $R$ contains 47 further $f$ terms and 28 further $D$ terms. No zero or pole in $R$ is 2. Every argument is a projective ratio of linear forms with determinant a unit away from 2,3,5. In total the $f$ terms use 32 unordered endpoint pairs. All endpoints of all terms are given by the roots of 18 primitive integer rows, including the constant row for infinity.

## 2. One prime

Require $p>7$, with the 18 endpoints distinct modulo $p$. Fix a generator of $\mathbb F_p^\times$ and write $\nu$ for the label of a coset of $H$, i.e. the exponent modulo $h$. Normalize each linear form by dividing its integer row by the signed gcd so its first nonzero entry is positive. Sort the two rows of each pair lexicographically. For every finite $a$ avoiding the endpoints make a binary vector with 32 blocks of length $h$. At pair $(U,V)$ place one bit at $\nu(U(a)/V(a))$. Require that the span contain
$$
                  e_0+e_j\quad(1\le j<h)
$$
in the block $(1,x-2)$ alone, zero elsewhere. At $p=71,h=2$ an explicit combination is given by
$$
                 a=3,5,7,8,11,12,17,19,20,26.
$$

Fix all the other inputs in (1). For any remaining tuple $z$, the function $f(a,z)$ on nonzero finite $a$ depends only on its coset by $4^E$ invariance. Thus all terms for one pair combine to one function of that block label. Scalar multiples and inversion of the ratio simply reindex this function. All $D$ terms are constant in $a$ away from the endpoints. A combination giving $e_0+e_j$ uses an even number of rows by parity in any block. It kills those constants. Since only one $f$ term uses this pair, its values are the same on all cosets. Its map permutes every remaining projective line, so
$$
                         f(a,z)=U_0(z)\qquad(a\ne0,\infty)
$$
for every $z$.

## 3. Exceptional inputs

Put $B(z)=f(\infty,z)+U_0(z)$ and $D'(A)=D(A\cup\{p\})+D(A)$ on subsets of the remaining primes. Directly from the doubling equation
$$
 B(z)+B(2z)=D'(S(z)).
$$
Change the $p$-coordinate of $x$ in (1) from generic to 2, keeping the others fixed. The terms in $R$ are unchanged. Writing $z=15/(x-2)$ on the other coordinates gives
$$
 B(z)=D'(S(z))+D'(S(2z+15)).
$$
This holds also at poles since all maps are projective. Combining the two equalities gives
$$
 D'(S(z))=D'(S(2z+15))+D'(S(4z+15)).
$$
Choose $z=0$ in any proposed subset of slots and a finite value outside $0,-15/2,-15/4$ elsewhere. The right side is zero. Hence $D'=0$ on all subsets, including when there are no other primes, and $B=0$. The infinity sum gives $f(0,z)=f(\infty,z)$ since $p-1$ is even. This proves independence from $p$, contradicting the zero-slice lemma.

## 4. An analytic bound

With distinct endpoints, a sufficient inequality is
$$
             2(p-17)>h^{19/2}(16\sqrt p+17).
$$
Indeed failure of the span test supplies a binary linear functional vanishing on all the vectors but nonconstant in the distinguished block. Exponentiate its evaluation as a sign $(-1)^b$, regarded as a function on 17 independently varying labels of nonconstant forms. Its mean is at most $1-2/h$ by varying just the label at $x-2$. The sum of absolute complex Fourier coefficients is at most $h^{17/2}$ by Parseval and Cauchy. On actual inputs every nonconstant Fourier mode gives a multiplicative character sum of magnitude at most $16\sqrt p+17$ by the Weil bound after omitting endpoints. A nonzero exponent modulo $h$ occurs at some distinct root. Since the actual mean is one this contradicts the inequality.

The script finds 268 qualifying primes among the 300 from 7 through 2000 when $d=p$. Four of them, 71, 313, 449 and 521, fail the [earlier nine-ratio span test](d15.md). Other primes in a support can absorb the order of 4. Neither span argument proves that a qualifying prime exists on every large support.

