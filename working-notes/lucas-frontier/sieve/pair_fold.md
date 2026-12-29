# Can the three levels disagree for every pair?

For distinct odd primes $p<s$, put $m=ps$. The question is whether the [simultaneous system (1)](pair_span.md#1-the-common-system) is inconsistent for every $m\ge21$, every cutoff and every allowed target column. **This remains open.** Here is one unbounded family, followed by a reduction valid for every pair. All sums of bits are in $\mathbb F_2$.

## A local obstruction without a size bound

If one prime is 19 and the other prime times the omitted factor $L$ is $3$ or $-3$ modulo 19, no solution exists. Equivalently $19\mid h$ and $h/19\equiv\pm3\pmod{19}$. This includes $L=1$, with either orientation. There is no bound on the other prime or $L$.

At level 19 combine the bits in each nonzero class modulo 19. For $b=h/19$, the target is $H_{19}((bu)^{-1})+H_{19}(b^{-1})$. Changing the sign of $b$ complements both bits. For example, at $a\equiv4$ use $u=7,14$. With $b\equiv3$ the two inverse residues are 10 and 5, and $b^{-1}=13$. The two equations have identical coefficients and opposite targets.

![The two binary rows at cutoff 4 have identical coefficients and different targets](pair19.svg)

The [certificate](Pair19.lean) gives a list of at most eight rows for each of the 19 possible cutoffs. Lean checks that the coefficients add to zero at every position while the targets add to one. The proof for the original paired floors is `unbounded19`. See the [scope and axiom report](pair-lean.md).

## Restore every nonzero row

Write $f_d(z)=(z\bmod d)\bmod2$. The floor row is
$$
 B_{d,u,a}(j)=f_d((u-1)j+a)+f_d(uj)+f_d(j)+f_d(a).
$$
Write $T(u)$ for the supplied target at a unit modulo $m$, including $T(1)=0$. For each $r\in\{p,s\}$ put $l=m/r$. Among the lifts of $x\ne0\pmod r$ there is one nonunit $u_0$ modulo $m$. Define $T(u_0)$ to be the lower target at $x$ plus the upper targets at all the other lifts. For this row only, **add to the coefficient** $B_{m,u_0,a}(j)$ the offset
$$
 O_{u_0}(j)=f_m(j)+f_r(j)+f_m(a)+f_r(a).
$$
Set $O_u=0$ on units. These corrected rows at every $u\ne0$ are equivalent to the three original levels. Indeed, as $u$ runs over the lifts, the arguments of each of the first two terms run through a complete fiber because $j$ is a unit. The parity sum over a fiber is its lower parity plus $\sum_{i=0}^{l-1}i$ modulo two. The two constants cancel. The last two terms repeat an odd number of times, leaving exactly the displayed offset when we add the lower row. The same operation recovers the lower row. [Lean proof of the fiber identity](PairReflect.lean).

An early calculation dropped the offset. Planting individual columns as known solutions exposed the error already at $m=15,a=0$. For example, on the fiber $u=3,8,13$ modulo 5 the offset for $j=7$ is $1$.

## Separate the two bits at opposite positions

Put $n=(m-1)/2$ and $|z|_m=\min(z\bmod m,(-z)\bmod m)$. We can take $0\le a\le n$ since replacing $a$ by $m-1-a$ and $j$ by $-j$ preserves the original rows. This follows by complementing the first and last residues about $d-1$ and negating the other two nonzero residues. Index positions by $U=\{1\le j\le n:(j,m)=1\}$. Write $Y_j=X_j+X_{-j}$ and $Z_j=X_{-j}$.

Add the equations for $1+v$ and $1-v$, for $2\le v\le n$. The result is
$$
 \sum_{j\in U} Y_j\left([|vj|_m>a]+[|vj|_m>j]+O_{1+v}(j)+O_{1-v}(j)\right)
 = T(1+v)+T(1-v). \tag{F}
$$

Indeed $f_m(b+x)+f_m(b-x)=[|x|_m>b]$ for $0\le b\le n$, by checking whether a residue wraps. Use $b=a,j$. The offset is unchanged by negating $j$. To check that both orientations have the same coefficient, add the two columns in a single row at $1+v$. The $f_m(j)$ and $f_m((1+v)j)$ pairs each contribute one and cancel. What remains is $[|vj|_m>a]$, unchanged under $v\mapsto-v$. These are the two [reflection lemmas](PairReflect.lean).

For a candidate $Y$ define
$$
 E(v)=T(1+v)+\sum_{j\in U}Y_j\left(B_{m,1+v,a}(j)+O_{1+v}(j)\right),\quad 1\le v\le n.
$$
The exact remaining condition is
$$
 E(v)=\sum_{j\in U}Z_j[|vj|_m>a]. \tag{R}
$$
Equations (F) and (R) together are **equivalent** to the original system. The positive choices of $v$ in (R) and the differences (F) recover every nonzero row except the tautology at 1. At $v=1$ the negative partner would be zero and is never needed.

## Compatibility without solving for Z

Write $G_d=(\mathbb Z/d)^\times/\{\pm1\}$, using positive representatives at most $d/2$. Convolution means $(A*B)(y)=\sum_x A(x)B(y/x)$. On $G_m$, let $A(x)=[x>a]$ and $W(j^{-1})=Z_j$. Then (R) restricted to units says $E=A*W$.

For $r=p,s$ let $\pi_r$ sum over the fibers of $G_m\to G_r$, put $C_r(x)=[lx>a]$ on $G_r$, and write $E_r(x)=E(lx)$. Equation (R) on the nonunits says $E_r=C_r*\pi_r W$. Since projection preserves convolution,
$$
 C_r*\pi_r(E|_{G_m})=(\pi_r A)*E_r. \tag{C}
$$
These are equations on $Y$ alone. If $A$ is invertible for convolution, (F) and (C) suffice. Take $W=A^{-1}*E|_{G_m}$, then cancel $\pi_r A$ in (C) using $\pi_r(A^{-1})$. For example, if $G_m$ has order a power of two and $A$ has odd support size, raising $A$ to the group order gives the identity by Frobenius in characteristic two.

For singular $A$, the program adds some necessary checks. A zero kernel gives zero output, a constant kernel gives constant output, and all constant-one kernels give the same sum of the $Z_j$. If $A$ has the same parity on every coset of a cyclic subgroup, the sums of $E$ over those cosets are all that parity times $\sum_j Z_j$. This follows by translating the cosets by $j$. The extra checks are not claimed sufficient in general. The [one-bit theorem](pair_glue.md) gives an exact criterion for (R), including singular kernels.

## Evidence and remaining question

Through $m\le600$, there are 116 pairs including 15 and 11,920,048 original choices of pair, cutoff and target. After identifying reflected cutoffs, (F) leaves 6,332 choices. Adding the compatibility checks leaves just $m=15,a=5,L\equiv7,8\pmod{15}$. The original elimination gives these and their reflections at $a=9$. Thus 115 pairs in the requested range pass. This is a Python calculation. The [Lean range theorem](pair-lean.md) goes through 300.

The unresolved step is to show that the prescribed inverse targets violate (F) or (R) for every larger pair. Counting equations cannot do that. Even (F) has false positives, and singular interval kernels can lose information in (C).

[Folded calculation](pair_fold.py) · [output](pair_fold.txt) · [planted checks](audit_pair_fold.py) · [original elimination](pair_span.py) · [direct output](pair_direct.txt)

~~~sh
python3 -B pair_fold.py | diff - pair_fold.txt
python3 -B audit_pair_fold.py
python3 -B -c 'from pair_span import pairs,eliminate
for p,s in pairs(600): print(p,s,list(eliminate(p,s)))' | diff - pair_direct.txt
~~~

The audit plants all 19,468 individual columns over the cutoffs through product 80, including the reflected half. It also checks the targets at the two complementary CRT idempotents in 29,052 cases. The two range tests share the target generator. The earlier [independent integer inverse check](audit_pair_span.py) covers products through 300.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, audit and implementation. Draft for independent review.
