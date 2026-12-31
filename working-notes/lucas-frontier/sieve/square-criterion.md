# When does a Lucas term add a new prime to odd order?

**Lean-checked reduction.** Take coprime integers $P,Q$ with $P\ne0$, $P^2>4Q$ and $4\mid Q$. Put
$$
U_0=0,\qquad U_1=1,\qquad U_{j+2}=P U_{j+1}-Q U_j.
$$
A witness at $n$ is a prime $\ell$ outside the discriminant $\Delta=P^2-4Q$ which first divides the sequence at $n$ and has odd valuation in $U_n$. The [Lean definition](SplitLucas.lean) specifies that $\ell\mid U_j$ exactly when $n\mid j$, as follows for such a first divisor by strong divisibility.

**For every $n>3$ the following are equivalent.**

1. There is no witness at $n$.
2. The absolute final factor $|C_n|$ is a square. Define $C_j$ successively by $U_j=\prod_{d\mid j,\ d>1}C_d$ for $j>0$.
3. There is a set of distinct positive proper divisors $s$ of $n$ such that
   $$
        |U_n| \prod_{j\in s}|U_j| \quad\text{is a square}.
   $$

Moreover, in that case **no prime dividing $n$ divides $C_n$**. The empty set is allowed. The test includes negative $P$, negative $Q$, and arbitrarily high powers of two dividing $Q$. To discuss nondegenerate Lucas sequences take $Q\ne0$. The formal reduction also works in the trivial case $Q=0$, where $|P|=1$.

![At P=3 and Q negative eight, the fourth term is 75. Removing the second term gives 25.](square-criterion.svg)

For $P=3,Q=-8$, the prime 5 first occurs in $U_4=75$, but occurs twice. The only other prime, 3, already occurred in $U_2$. Thus there is no witness. Dividing by $U_2$ gives $C_4=25$, while multiplying by $U_2$ gives $225=15^2$. These are the two tests above. The cutoff $n>3$ matters for the coprimality assertion. With $P=1,Q=-8$, $U_3=C_3=9$ has no witness and shares a factor with 3.

## Why should an old prime cause trouble?

Every prime dividing $C_n$ away from $n$ is a first prime outside the discriminant and has the same multiplicity as in $U_n$. This is the [order argument](../../lean/FirstPrimes/CycloOrder.lean) applied to the [signed divisor product](SignedFactors.lean). Thus failure implies even multiplicities away from $n$. A prime dividing both $n$ and $C_n$ could still obstruct squareness. The previous [split-factor draft](split-four.md) retained this possibility at $p^a$ and $2p^a$. Here is how to get rid of it.

Write $n=mp$ for such a prime $p$. The recurrence rules out 2 and the primes dividing $Q$. The order of the reduced root ratio is $n/p^{v_p(n)}$ and divides $p-1$ or $p+1$, including order one for coincident roots. Every other prime dividing $n$ is therefore smaller than $p$, so $p$ is unique.

Let the roots be $\alpha,\beta$ and put
$$
T_r(d)=U_{dr}/U_d,\qquad V_d=\alpha^d+\beta^d.
$$
This is the same recurrence in $r$ with coefficients $V_d,Q^d$. Modulo $p$ the two roots sampled at $m$ coincide at a nonzero element. In particular $p\mid D_m=V_m^2-4Q^m$ and $p\nmid V_m$. Also $C_n\mid T_p(m)$. For $p>3$ the expansion at coincident roots gives
$$
  2^{p-1}T_p(m)=pV_m^{p-1}+\binom p3 V_m^{p-3}D_m
              \pmod {p^2}.
$$
The second term vanishes modulo $p^2$. For $p=3$ the order divides 4, and when $n>3$ and $3\mid n$ one needs to check that $3\mid U_m$. Indeed the coincident sampled roots give this if the original roots were distinct modulo 3. If the original roots coincide then $n$ is a power of 3, so $3\mid m$ and again $3\mid U_m$. Thus $9\mid D_m=\Delta U_m^2$ and $4T_3(m)=3V_m^2+D_m$ gives the same conclusion. Hence $p$ occurs exactly once in $C_n$. Under failure this would force $|C_n|=p y^2$.

## Two evaluations of one Jacobi symbol

Normalize to $P>0$ first. At any sampling depth $d>0$, set $B=V_d$, $D=-Q^d$ and $u_i=T_i(d)$. Thus $u_{i+2}=B u_{i+1}+D u_i$. The terms and $B$ are positive, $4\mid D$ and $\gcd(B,D)=1$. For coprime positive $i,j$, the symbol is
$$
   \left(\frac{u_i}{u_j}\right)
     = \left(\frac{D}{B}\right)^{(i-1)(j-1)/2}.
$$
This is the divisible-by-four case of [Granville, Corollary 6.3](https://arxiv.org/abs/1212.6306), with the additive recurrence convention. The Lean proof derives it directly. All the terms are odd, and odd subscripts give terms congruent to 1 modulo four, so reciprocity has positive sign. Write $D=4c$. The symbol $(D/u_{j+1})$ equals $(c/u_{j+1})$ and depends only on $u_{j+1}\bmod 4|c|$. Here $u_{j+1}\equiv B^j\bmod D$, giving $(D/B)^j$. For $D=0$ the positive sequence is constant at 1. The recurrence now determines the adjacent symbols successively, and $u_{i+j}\equiv u_{j+1}u_i\bmod u_j$ gives the Euclidean step. For negative $P$ the sampled terms at equal subscript parity acquire identical signs and the denominator is taken in absolute value.

Choose a positive odd $r$ nonsquare modulo $p$. Coincidence gives $T_r(m)\equiv r(V_m/2)^{r-1}\bmod p$, a nonsquare. On the other hand,
$$
       \left(\frac{T_r(m)}{|C_{mp}|}\right)=1.
$$
To see this, take $m=da$ with $p\nmid a$. Against $|T_p(d)|$, the numerator $T_r(m)=T_{ar}(d)/T_a(d)$ gives symbol one by the equal parities of $a,ar$ and their coprimality to $p$. The divisor product for $T_p(d)$ consists of $C_{kp}$ for $k\mid d$ with $p\nmid d/k$. Induct on $d$ with the numerator fixed. Each proper $k$ has the same property since $m/k=a(d/k)$, leaving symbol one for $|C_{dp}|$. Take $d=m$. This contradicts $|C_n|=py^2$, which gives symbol zero or minus one. This proves the coprimality assertion and the square condition.

## Why the product test is exact

A witness has odd multiplicity in a product containing $|U_n|$ once and any earlier positive terms. Such a product cannot be square. Conversely, modulo squares the divisor product lets us replace each $|C_j|$ by $|U_j|$ times smaller factors. Repeating down the divisor lattice and cancelling duplicate terms yields the claimed set. The formal proof uses symmetric difference of finite sets and cancels nonzero squares by divisibility. It never has to enumerate the subsets.

| Lean entry point | What it proves |
|---|---|
| [SampleComplete](SampleComplete.lean) | Sampled symbol law for both signs of $P$, coprimality and squareness at failure |
| [SquareCriterion](SquareCriterion.lean) | Witness if and only if the absolute final factor is nonsquare |
| [SquareRelations](SquareRelations.lean) | Failure if and only if there is a square product on divisors, with the last term included once |
| [Lattice comparison](lattice-digit.md) | A separate approach to excluding those squares in certain families |

Run [verify_lattice.sh](verify_lattice.sh) to reproduce the Lean checks. The reduction does not imply eventual absence of squares. The [full lattice construction](four-families.md) now proves consecutive cutoffs for positive $Q$ with $v_2(Q)=2$ or $3$. We make no claim of priority. Ian Doxsee used Astra 6.3 extensively for the research, exposition and formalization.
