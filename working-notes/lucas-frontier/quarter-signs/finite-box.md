# An explicit finite reduction for all Lucas indices above 30

[All indices](AllIndices.lean) · [Finite decision](FiniteLucas.lean) · [Coefficient theorem](CoefficientBox.lean) · [Independent audit](audit27.md) · [Index bound](height27.md) · [Check log](finite-box-checks.txt)

Let $U_0=0,\ U_1=1,\ U_{j+2}=P U_{j+1}-Q U_j$. Assume $P,Q$ are nonzero coprime integers, $\Delta=P^2-4Q\ne0$, and no positive term vanishes. A witness at $n$ is a prime dividing $U_n$ to **odd** multiplicity which divides neither $\Delta$ nor any earlier positive-index term.

**Theorem.** There is an explicit integer $R$ such that every admissible pair satisfying $|P|>2R$ or $|Q|>R^2$ has a witness at **every** $n>30$. There is also an explicit finite set defined using integer arithmetic whose members are exactly the failing triples $(n,P,Q)$ with $n>30$. The formulas below determine both without any data about exceptional points on curves.

The earlier [window](price-review.md) bounded the index but left the coefficients unrestricted below its lower endpoint. The new coefficient bound applies to every $n>30$ with no condition on the factorization of $n$. This closes the effectiveness gap. **Emptiness remains open.** The finite calculation is far beyond practical enumeration.

## Explicit formulas

Write $\varphi=\varphi(n)$. For $n>30$ define

$$
 j=\left\lfloor\frac{4n}{\varphi-8}\right\rfloor+1,\qquad
 w=2^{64000j},\quad k=2^{w^{50}},\quad T=2^{k^3},\quad B(n)=2^{2(T+4n)}.
$$

Failure forces $|P|\le 2B(n)$ and $|Q|\le B(n)^2$. In Lean, $B$ is `Granville.RationalTriple.volume`. For the completely integer formulation take

$$
 b_0=2^{2(2^{5800})^{300}},\qquad
 L=2^{1443 b_0^{10000}},\qquad
 R=\max_{31\le n<L} B(n).
$$

The [previous tail](AboveThirty.lean) excludes $n\ge L$. The new [sharper tail](Height27.lean) can replace $L$ in the mathematical bound by $\lceil\exp(1000 b^{10000}+2 b^{7000})\rceil$ for $b=2^{\lceil \lceil e^{4000}\rceil^{300}/\log 2\rceil}$. The integer version avoids evaluating real ceilings.

For each $31\le n<L$ use the smaller box for that $n$. Check admissibility by testing coprimality and $PQ\Delta(P^2-Q)\ne0$. Define

$$
 C=\operatorname{lcm}_{p\mid n,\ p\ {\rm prime}}|U_{n/p}|,\qquad
 A=|U_n|/C,\qquad D=A/\gcd(A,n).
$$

Keep exactly the triples for which $D=\lfloor\sqrt D\rfloor^2$. The [audit](audit27.md) proves this criterion in both directions, even for $n>12$. In particular it handles repeated prime factors and $D=1$.

## Why the bound works

1. **Pay once for everything inherited.** Let $\alpha,\beta$ be the roots, $H=\max(|\alpha|,|\beta|)\ge1$. The [cyclotomic factorization](OldBound.lean) bounds $C$ by $(2H)^{n-\varphi-1}$. The lcm divides one integral product over the proper divisors, so overlaps do not accumulate.

2. **Make a rational abc triple.** Let $v=|\alpha^n+\beta^n|$, $q=|Q|$, $u=|U_n|$ and $d=|\Delta|$. The identity $V_n^2-\Delta U_n^2=4Q^n$ makes one of $v^2,4q^n,du^2$ the sum of the other two. All are positive by admissibility and doubling. Divide out the common gcd, which divides four since $V_n$ is coprime to $Q$. Write the reduced triple as $a+b=c$. Both $|\alpha^n\pm\beta^n|\le2\sqrt{c}$, hence $H^{2n}\le4c$. This avoids any lower bound on the difference of two nearly cancelling powers. See [LucasArch27](LucasArch27.lean).

3. **Charge squares at half cost.** Failure gives $rA=y^2$ with $1\le r\le n$. Thus $Cy^2=ru$, so all primes of $u$ divide $Cy$. The [radical estimate](RationalTriple.lean) gives

$$
 \operatorname{rad}(abc)^2\le(4vqd)^2 Cnu.
$$

Using $v,u\le2H^n$, $q\le H^2$, $d\le4H^2$ and the bound on $C$, [RationalBudget](RationalBudget.lean) proves

$$
 2\log\operatorname{rad}(abc)\le(4n-\varphi+7)\log H+2n+11.
$$

4. **Choose precision separately for each index.** By [PhiTwelve](PhiTwelve.lean), $\varphi(n)\ge12$ above 30. Thus $\eta=1/j$ lies in $(0,1/2)$ and $4n\eta\le\varphi-8$. If $\log c\ge T$, the [OpenAI rational bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ABC/Effective/Statement.lean) gives $(1-\eta)\log c<\log\operatorname{rad}(abc)$. Comparing with $\log c\ge2n\log H-2$ gives

$$
 (\varphi-7-4n\eta)\log H<2n+15.
$$

The coefficient on the left is at least one. If instead $\log c<T$, the direct height estimate gives $2n\log H<T+2$. In either case $\log H\le T+4n$, hence $H\le B(n)$ and the claimed bounds follow. The independent uniform cutoff in $n$ makes it legitimate to use an index-dependent precision. No uniform lower bound for $\varphi(n)/n$ is needed.

## Formal scope and reproduction

In `Granville.FiniteLucas`, the statements are

| Lean theorem | Content |
|---|---|
| `failed_inside` | The sharper index bound and both coefficient bounds hold simultaneously. |
| `correct` | The finite Boolean calculation returns true if and only if the universal claim holds. |
| `complete` | The computed finite set has exactly the failing triples. |
| `exceptional_iff` | Projecting the set gives exactly the pairs that ever fail above 30. |
| `all_indices` | Outside the single coefficient rectangle every index above 30 works. |

The proofs use Lean 4.34.1. Use the pinned [OpenAI math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean) Lake environment with its effective rational abc dependencies built. Include the existing Lucas builds through [PriceReview](PriceReview.lean) and [SquarefreeFrontier](SquarefreeFrontier.lean) in `LEAN_PATH`, including the generated LucasPrice modules and the current [BoxSplit](BoxSplit.lean) with the Parts structure. From this directory run

```sh
sh check-finite-lucas.sh /absolute/path/to/math/lean
```

The [isolation script](isolate-rational.py) gives the overlapping declarations of the original rational proof fresh names to coexist with the [LucasPrice adaptation](algebraic-price.py). It rebuilds 23 modules from the pinned sources by import and identifier substitutions. The exported rational statement is the original LogRadicalBound. The [driver](check-finite-lucas.sh) compiles the project modules and replays their declarations and the isolated modules with leanchecker. The endpoint proofs use only propext, Classical.choice and Quot.sound. Evaluating the Boolean or constructing the finite set is unnecessary for checking the proofs.

## What remains

The coefficient bounds are too large even to write in decimal. For scale, $j\ge5$, so already $w\ge 2^{320000}$. Any practical proof must rule out squares inside the remaining region without iterating over it. One specific target is the small-height case $\log c<T$, where this use of abc supplies no radical inequality. The separate [geometric audit](geometry27.md) explains why the earlier two-direction condition can be automatic and gives stronger local rank tests on paper. These require additional rank control and play no role in the Lean reduction.
