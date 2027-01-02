# What the rational margin measures for an individual Lucas pair

[Exact tests](Cofactor29.lean) · [Uniform margin](Margin29.lean) · [Primitive layer](Layer29.lean) · [Earlier test](height28.md)

Use an admissible pair, $u=|U_n|$, $v=|V_n|$, $q=|Q|$, $d=|P^2-4Q|$ and $o=\mathrm{lcm}_{p\mid n}|U_{n/p}|$, with $p$ prime. The last layer is $L=u/o$. Divide the magnitudes $v^2,4q^n,du^2$ by their gcd and order them into the coprime trace triple $a+b=c$ as in `fromLucas`. Define
$$
 w=\begin{cases}v&2\mid v,\\2v&2\nmid v,\end{cases}
 \qquad B=wqdo,\quad R=\operatorname{rad}(abc),\quad
 M=(wqd)^2ou=B^2L.
$$
All the bounds and divisibility statements here concern this same triple.

## The cofactor is an exact test

* For $n>3$, failure to find a primitive prime of multiplicity **one** is equivalent to $M=R^2J$ with $J$ an integer. See `triple`.
* For $n>12$, failure to find a primitive prime of **odd multiplicity** is equivalent to $M=R^2J$ with $J$ an integer satisfying the square or single-twist test from [LucasTwist](LucasTwist.lean). See `exactOdd`. Specifically, $J$ or $rJ$ must be a square, where $r$ in the latter case is a prime divisor of $n$ and every divisor of $n$ coprime to $r$ is at most $r+1$.

The parity normalization uses the fact that the prime 2 is already covered by $v$ when $v$ is even. Conversely the older criterion with $2v$ always follows from divisibility with $w$. The second test follows from $B^2 L=R^2J$ by cancelling squares, for both the untwisted and twisted conditions. This keeps track of the integrality lost when a divisibility is turned into a real bound.

## A stronger margin and its limit

For every $n>30$, `massMargin` gives the unrounded margin with the full cost $\tfrac12\log M$ in place of $\log R$. Under the previously proved size condition
$$
 n\ge 10000\quad\text{or}\quad |P|\ge 2 e^7\quad\text{or}\quad |Q|\ge e^{14},
$$
`gap` gives
$$
 \log c-\tfrac12\log M\ \ge \max\left(\frac{\varphi(n)}{24n}\log c,\frac{\varphi(n)}{24}\log 2\right).
$$
This holds for **every** admissible pair in this range, including those where the primitive prime exists. The statement uses no ABC threshold. The main step is the uniform estimate
$M^2\le64c^3q^4d^3o^2$, coming from $w^2\le4c$ and $du^2\le4c$. Then the old-product estimate in [Margin28](Margin28.lean) applies directly.

When $M=R^2J$, the left side equals $\log(c/R)-\tfrac12\log J$. Thus a hypothetical exception would need the full earlier positive gap **plus** $\tfrac12\log J$ in $\log(c/R)$. The theorem `joint` keeps this excess and the odd-multiplicity condition on $J$ together. The margin by itself cannot detect the arithmetic failure because it already holds before imposing integrality.

## Where the excess comes from

Write $g=\gcd(n,L)$ and $A=L/g$, the primitive part established in [Audit28](Audit28.lean). Write $W=\operatorname{rad}(A)$ and $T=B/\operatorname{rad}(B)$. For $n>12$, [Layer29](Layer29.lean) proves
$$
  R=\operatorname{rad}(B)W.
$$
The two factors have disjoint support. Every prime of the primitive part is absent from $2vqd$ and the old terms. Conversely a prime of $u$ outside $B$ has first occurrence at $n$ and lies outside the discriminant. The gcd removed from the triple divides 4 and some term of every positive additive triple is even. Thus the reduction preserves all relevant primes, including 2. These facts are checked in `rawSupport`, `outside`, and `radicalSplit`.

The odd-multiplicity test is now equivalent to asking whether there exists an integer $t>0$ with
$$
 A=(Wt)^2.
$$
Existence means failure. Indeed when the primitive part is a square, its square root contains every one of its primes. The cofactor is then exactly
$$
 J=g\,(Tt)^2.
$$
See `primitiveSquare` and `cofactorSplit`. The theorem `layerGap` combines this exact factorization and both positive gap bounds in a single statement. Combining this identity with the positive margin forces the additional gap
$$
 \tfrac12\log J=\tfrac12\log g+\log T+\log t.
$$
Here $T$ counts all multiplicities beyond the first in the combined old, coefficient and trace factors, including shared primes. The factor $t$ counts the extra powers in the primitive square root. Its smallest possible value, 1, would mean that all primitive primes occur exactly twice. The estimates leave this case open.

## Checking

Build against the Lean 4.34.1 environment for Exact28 and Pressure28. All new statements are in `Granville.Cofactor29`.

~~~sh
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for name in Cofactor29 Margin29 Layer29
do
  lean -o "$out/$name.olean" "$name.lean" || exit 1
done
~~~
