# From weighted factors to all labels

> See the [combined transport review](transport-review.md) for the current proof boundary, revised degree and scale choices. The checked endpoint now takes only the target factorization as an input.

[FactorLengths.lean](FactorLengths.lean) proves **Granville.FieldData.of_weights**. For a Lucas pair, a positive split $n=mk$, its field with the known spanning family, and a setup $p$, the theorem takes

* **WeightData**, consisting of the target factors over $\mathcal O_K$, their size and valuation estimates, and scalar price budgets,
* **RoutesAt**, the transport theorem for the fixed one-variable jet shape, for all label vectors obeying the given coordinate house and congruence bounds.

It returns a code and **Inputs** for the actual twisted triple. The arithmetic proof constructs all digits, all replacements and the necessary exact, nonzero additive relations. No digit representation, lattice rounding constant, coprimality of an auxiliary prime with the clearing factor, or lifting theorem is assumed.

## 1. Rounding and expansion

Write $d=[K:\mathbb Q]$, $h=\operatorname{ht}(\alpha/\beta)$. Among the spanning family $\zeta^i,\alpha\zeta^i$ choose a linearly independent spanning subfamily. All its entries are integral with house at most $e^h$ and there are at most $d$ of them. Express any $x\in K$ in that basis and round down its rational coefficients. This gives $y\in\mathcal O_K$ with $|x-y|_v\le d e^h$ at **every** infinite place. In particular modulo a positive integer $N$, every integral residue class has a representative of house at most $N d e^h$. [LucasRounding.lean](LucasRounding.lean) proves these bounds even if the given products have many dependencies.

Suppose $B_{ij}$ are the factor log budgets, $U\le Z$ the clearing error, $Z\ge1$ and $H+1\le (b-2)Z$ for $b=p.k$. Choose
$$
R=\lceil e^Z\rceil,\qquad n_{ij}=\lfloor B_{ij}/Z\rfloor+3 .
$$
The code fits the $b+1$ slots in each block. The maximum weighted degree is at most $b+3E^2$. This uses $\sum_j j B_{ij}\le H+1$ with $j$ indexed from 1. The inequality $B_{ij}+2Z\le n_{ij}Z$ leaves room to retain the high-power saving unchanged.

Write $C=d e^h$. To obtain $n$ digits for $x$, allow the invariant $|x|_v\le R^n+2C$. The lowest digit $u$ has house at most $RC$ by rounding. Then
$$
|(x-u)/R|_v\le R^{n-1}+2C/R+C\le R^{n-1}+2C.
$$
The last quotient has house at most $R+2C$. [LucasEncoding.lean](LucasEncoding.lean) constructs the actual digit polynomials with a single shared base and pads unused coordinates with zero. All coordinates have house at most $R(1+2C)$.

## 2. Restoring the sum at every auxiliary prime

Use $M=\ell^s$. Suppose the target products are $D a_i$ for a positive integer $D$ and the twisted triple $a_0+a_1=a_2$. The integral Bézout identity for $a_0,a_1$ follows from that for $P,Q$ and the unit property of $\zeta$.

Round all coordinates modulo $DM$. For each factor that becomes zero, add $DM$ to its constant digit. This preserves all residues and ensures that each of the three resulting products $A'_i$ is nonzero. Then $A'_i=D A_i$ and $A_i\equiv a_i\bmod M$. This cancellation is an equality over the integers of the field, so it remains valid even when $\ell$ divides $D$.

Choose small lifts $x,y$ of the Bézout coefficients modulo $DM$. Put $w=(x,y,0)$ and set
$$
u_i=x A_0+y A_1-w_i(A_0+A_1-A_2).
$$
Then $u_i\equiv1\bmod M$ and $u_0 A_0+u_1 A_1=u_2 A_2$. Multiply the digits of the exponent-one factor in block $i$ by $u_i$. Each product is still nonzero because $M$ is a nonunit. [IntegralReplacement.lean](IntegralReplacement.lean) checks this for arbitrary number fields and the actual digit form.

The final log house bound for each replacement coordinate is
$$
 b^3\big(U+100s\log H+\log d+h+3\big)
$$
when $D\le e^U$ and $\ell\le H^{100}$. The proof works at all replacement primes simultaneously.

## 3. Remaining construction

[FactorInputs.lean](FactorInputs.lean) connects these labels to the existing [height criterion](HeightCriterion.lean). The remaining arithmetic problem is to construct the **weighted factors** themselves with the prescribed product identity, archimedean deficit, finite valuations and compatible numerical budgets. In the [original draft](effective-tail.md) that part uses fractional ideal decompositions and Minkowski. The proof here starts from those factors. The **RoutesAt** hypothesis only uses the coordinate house bounds and congruences.

## Reproduction

Using the Lean 4.34.1 environment of the [height check](effective-review.md#reproduction) with the previous height and Lucas modules, FoldedTurn and their dependencies on the Lean path, run the following from this directory.

~~~sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
modules="IntegralReplacement LucasRounding LucasEncoding FactorInputs FactorLengths"
for name in $modules
do
  lean -o "$out/$name.olean" "$name.lean"
done
leanchecker -v $modules
~~~

[Arithmetic checks](arithmetic-replay.txt)
