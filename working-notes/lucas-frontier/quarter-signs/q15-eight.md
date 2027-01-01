# The extra identity when both 3 and 5 are missing

This is a proof draft using the arithmetic inputs of [the transfer note](q15-arithmetic.md) and the zero-slice lemma in [the odd test, §§1–3](q15-odd.md). The nonvanishing input there is the project's *Mixed digits* theorem. The symbolic calculation here is a finite sum of identities over the rationals, valid simultaneously for all the allowed levels. [The verifier](check_q15_eight.py) uses only Python's standard library.

## 1. Binary result

Let $d>1$ be odd, squarefree and coprime to 15. Use $K=15d$. The following two conditions cannot hold together.

* The function $\delta_2\delta_3\delta_5 T_d$ vanishes identically.
* The quarter word $W_{8K}(t)$ is constant on each gcd class modulo $d$ for $t\equiv1\pmod{16}$ divisible by 15.

In particular the **eight** entries of the arithmetic transfer are settled. The case of just 5 missing follows from [the previous proof](q5.md) or the separate single-prime argument. We may assume the largest prime $p$ of $d$ is at least 19 since [deletion](smooth.md) already settles the bounded cases.

Use $X=\prod_{r\mid d}\mathbb P^1(\mathbb F_r)$ over primes $r$. We write the last two coordinates of $F,J$ in order **3 then 5** here, reversing the order in the odd-test note. The maps in the argument are projective, with determinants units at every prime of $d$. For $x\in X$ let $S(x)$ consist of the slots at zero or infinity. Put $f(x)=F(x,0,0)$. As in [the proof for 5, §3](q5.md), the first condition implies
$$
 J(x,0,0)=f(x)+f(2x)=D(S(x)).
$$
Indeed the floor comparison at $15b$ gives $\delta_3\delta_5 T_d(2b,u)$ by inclusion-exclusion, and the factor move covers infinity. We also have $f(x)=f(-x)=f(30/x)$ by negation, swap and moving both primes.

The second condition supplies a bit $E(S(t))$ on affine inputs $t$ modulo $d$. By the conductor-eight formula [at 5, (5)](q5.md), valid here since $8\mid\varphi(K)$, the arguments at 3 and 5 in the first term are $(1,2)$ and those in the second are $(\infty,\infty)$. Thus for $y=(t-1)/2$,
$$
 J(y,1,2)=E(S(2y+1))+D(S(y/(2y+1))).                          \tag{1}
$$
This extends over every projective slot by the infinity sum, exactly as in [the proof for 5, (6)](q5.md). At each new infinity, the $E$ support receives that prime once in the finite sum and the $D$ support receives it twice.

## 2. Two finite sums of identities

The sums yield
$$
 D(S(2x-1))=0,                                                   \tag{2}
$$
and then
$$
 \begin{aligned}
 f((4x-3)/(x-1))+f((x+3)/(x+2))
 &=E(S(2x+1))+E(S(4x-3))\\
 &\quad +E(S((x-1)/(3x-1)))+E(S(x/(3x+4))).                   \tag{3}
 \end{aligned}
$$
Here is a reproducible specification. The lists of five and 29 substitutions are named FIRST and SECOND in [check_q15_eight.py](check_q15_eight.py). Each entry $(n,(a,b,c,e))$ takes the vanishing expression numbered $n$ at $u=(ax+b)/(cx+e)$. Add the expressions in each list modulo two.

* Number 0 is (1) at $y=u+1$, with $J$ expanded by the four-term identity. This gives
$$
 F(u,0,1)+F(-u/(u+1),0,2)+E(S(2u+3))+D(S((2u+3)/(u+1))).
$$
* Number $1+6i+j$, for $0\le i\le3$, $0\le j\le5$, is the four-term expression $J(U)+F(U-1)+F(1-1/U)$ at $U=(u,i,j)$. Here $i=3$ and $j=5$ encode infinity. The maps apply to all three arguments.
* Number $25+i$ sums $F(u,i,j)$ over all $j$, and number $29+j$ sums it over all $i$. Both are zero by the infinity sum for $F$ proved in [the zero-slice note, §1](q15-odd.md).

To reproduce the reduction, eliminate the first auxiliary coordinate by the factor move at infinity, negation at $-1$ and
$$
 F(u,1,j)=J(1-u,0,1-j)+F(2-2/u,0,2-2/j)
$$
at 1. This identity follows by applying the four-term rule at $(1-u,0,1-j)$ and using swap and negation. Expand $J$ by doubling. Move infinity at 5 and use negation on its negative entries. The two remaining nonzero slices are invariant under $6/u$ and $-6/u$, respectively, by swap and the factor move at 3. They cancel from both lists. For $f$ use the two symmetries of §1 and add $D(S(u))$ each time a factor of two is removed from numerator or denominator. A support term is specified by the unordered pair of its zero and pole. Clearing row factors in these pairs is valid since all determinants have prime factors only in $2,3,5$, checked by the script. The first list leaves precisely (2), so $D$ vanishes on every set. Dropping all $D$ terms in the second list yields (3).

## 3. Why the remaining error disappears

Choose any set $B$ of slots, take $x=-1/2$ there and $x=0$ elsewhere. For either choice the first argument of $f$ in (3) is twice the second. Hence the left side vanishes by (2). The four supports are $B,\varnothing,\varnothing,B^c$. No other exceptional value enters since all primes are at least seven. Therefore
$$
                         E(B)=E(B^c).
$$
A function of the support bits with this symmetry has zero coefficient on their full product. Indeed that coefficient is the sum over all subsets and the subsets pair off. Each term on the right of (3) is consequently a sum of functions missing at least one prime coordinate of $d$. Call such functions old.

On setting $w=(x+3)/(x+2)$ we have now proved, modulo old functions,
$$
 f(w)\sim f\left(\frac{11w-15}{3w-4}\right),\qquad
 f(w)=f(2w)=f(-w).
$$
The first map has determinant one, takes zero to $15/4$ and infinity to $11/3$. At the largest prime $p\ge19$ both images are finite and nonzero. The scaling subgroup generated by $2,-1$ has order at least six, as order dividing four would give $p\mid15$. The orbit-count argument of [the proof at 3, §4](q3.md) supplies a motion of order $p$ acting only at $p$ and a conjugate fixing a different point. Indeed the orbit of zero has at least seven points and there is no common fixed point. The same stabilizer count gives divisibility of the projected group order by $p$. Raising a lift to the product of the orders of the smaller projective groups isolates it.

Old functions are preserved by these coordinatewise permutations. The class of $f$ in the quotient by old functions is therefore fixed by both isolated motions. That quotient is the tensor product over the primes of the individual function spaces modulo constants, by choosing a basis beginning with the constant function in each slot. In the $p$ factor an invariant class under an odd-order motion can only change by a constant, necessarily zero by iterating. The two motions together act transitively, so their common invariant space in this factor is zero. Expanding in a basis of the other factors gives the same conclusion in the tensor product. Thus $f$ is old. This contradicts the zero-slice lemma and proves the result.
