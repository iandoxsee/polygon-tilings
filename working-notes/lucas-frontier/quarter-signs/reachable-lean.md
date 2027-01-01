# Detecting every actual index vector with sparse binary rows

[Exact test counts](reachable.md) · [Earlier field construction](targeted.md) · [Lean for small supports](Reachable.lean) · [Lower bound](ReachableLower.lean) · [Arbitrary supports](ReachableSupport.lean)

**New general construction.** Write $N=3d$ with $d\ge7$. On the additive group $\mathbb Z/N$ form the indicator $L$ of
$$
                        \{0,1,3,d,d+1,d+3\}.
$$
Use the following **$d$ explicit rows of weight at most 12**:
$$
             f_x(t)=L(t+x)+L(t-x)\pmod2,\qquad 1\le x\le d.
$$
Then for **every** translate $t$ and finite list of shifts $a_i$ such that the cyclic subgroup of each $a_i$ contains $d$, at least one row satisfies
$$
                    \left(\prod_i(1+\sigma_{a_i})f_x\right)(t)=1,
                    \qquad \sigma_a f(t)=f(t+a).
$$
There are no restrictions on repetitions or list length. For $N=3^k$, $k\ge3$, the subgroup condition is just $a_i\ne0$ modulo $N$. This gives a sparse version of the half-dimension test in [Targeted §3](targeted.md), with an elementary proof that also works when $d$ has other prime factors.

For the Lucas application at $M=3^{k+1}$ identify $G=(\mathbb Z/M)^\times/\{\pm1\}$ with $\mathbb Z/N$ by sending 2 to 1. The input list is the class of each distinct index prime, and $t$ is the class of $n/\operatorname{rad}(n)$. The nonzero-shift condition excludes 3 and primes $\pm1\bmod M$. The displayed expression is the row's pairing with $v_n$ by expanding the product. Under the supply theorem of [Reachable §2](reachable.md) the rows can thus be prescribed modulo constants for typical coefficients. As there, further tests can handle a twist. This is **formal vector detection**. It does not establish that a fixed sequence supplies the required local primes. The sparse formula addresses the choice of rows, independently of their arithmetic realization.

## Why it works

Call a binary word $F$ balanced if $F(y)+F(y+d)+F(y+2d)=0$ for every $y$. The word $L$ is balanced and admits no reflection $y\mapsto j-y$ preserving it. Indeed that would give a reflection of $\{0,1,3\}$ modulo $d$. Examining 0, 1 and 3 rules this out when $d\ge7$.

The operator $D_a=1+\sigma_a$ preserves balance. On balanced words it is injective when $d\in\langle a\rangle$, since invariance under translation by $a$ gives invariance by $d$ and hence vanishing by balance. It also preserves absence of reflections. If $D_a F$ is symmetric about $y\mapsto j-y$, then
$$
                 D_a\big(F(y)+F(j+a-y)\big)=0.
$$
The input in parentheses is balanced, forcing $F$ itself to be symmetric.

Consequently $H=(\prod_iD_{a_i})L$ is balanced and has no reflection. For each $t$ the function $B(x)=H(t+x)+H(t-x)$ is therefore nonzero somewhere. It is even and balanced, and $B(0)=0$. If it were zero at $1,\ldots,d$, evenness would give zero on $2d,\ldots,3d$ and balance would fill the remaining interval. This proves the claim since the operators commute with the two translations in each row.

## Checked scope

The Lean files are self-contained with `import Std` under Lean 4.24.0. Use the following commands in this directory.

~~~sh
lean -DwarningAsError=true Reachable.lean
lean -DwarningAsError=true ReachableLower.lean
lean -DwarningAsError=true ReachableSupport.lean
~~~

* [Reachable.lean](Reachable.lean) proves periodicity, the two-color-coordinate construction for $p,p^2,pq$ and the impossibility of one normalized binary row even for $p^2,pq$. It also proves the general label construction for every $p^e$ simultaneously with $pq$. The first coordinate is $k-v_3(a)$ on a nonzero residue, encoded by ordinary bitwise XOR. The second is a single digit bit. The first coordinate lies in $0,\ldots,k$, so both together fit in $\lceil\log_2(2k+1)\rceil$ bits for $k\ge1$.
* [ReachableLower.lean](ReachableLower.lean) proves `lower`. An arbitrary periodic map separating all consecutive multiples of every nonzero shift takes at least $2k+1$ distinct values, witnessed by a duplicate-free list of this length. Encoding that many values in bits gives the matching lower bound. The file also proves `top_step`, that some multiple of each nonzero class modulo $3^{k+1}$ is $3^k$ modulo $3^{k+1}$.
* [ReachableSupport.lean](ReachableSupport.lean) proves `ReachableSupport.sparse_rows` over integers with the subgroup condition written $na=d+t(3d)$ for some natural $n$ and integer $t$. The theorem includes the explicit six-point word, arbitrary differences, row compression and actual binary evaluation. Passing from the natural residue equality in `top_step` to this integer equality is ordinary congruence arithmetic.

The bit-count interpretation, folded-group coordinates, weights of the rows, connection with the Lucas factors, Kummer supply and twist exclusion remain paper arguments. The checks do not use the earlier finite Python sweep as an axiom.
