# The exact divisibility behind Lucas radical estimates

For an admissible Lucas pair and $n>3$, write $u=|U_n|$, $v=|V_n|$, $q=|Q|$, $d=|P^2-4Q|$ and
$$
  o=\operatorname{lcm}_{p\mid n,\ p\ \mathrm{prime}} |U_{n/p}|.
$$
Here **failure** means there is no odd prime away from $QD$ that first occurs at $n$ and occurs to multiplicity exactly one, with $D=P^2-4Q$. This includes every failure of the desired odd-multiplicity rule. A prime appearing to multiplicity three can distinguish the two rules.

## An exact test at every height

[Exact28](Exact28.lean) proves
$$
 \text{failure}\quad\Longleftrightarrow\quad
 \operatorname{rad}(u)^2\mid d\,o\,u.
$$
For each prime dividing $u$, one copy is already present in $u$. Another copy comes from $d$, from $o$, or from a second occurrence in $u$. If all three sources fail, the prime is primitive and simple. Here we used the Lucas rank property to detect earlier occurrences using only the terms $U_{n/p}$. The standard Lucas argument removes 2 and primes dividing $Q$ for $n>3$. The prime-by-prime argument then combines by coprimality. This proves both directions of `exactU`.

The same information survives reduction to a rational triple. The three positive integers $v^2,4q^n,du^2$ satisfy an additive relation in some order. The common divisor is a divisor of 4 by coprimality of $v$ and $q$. Divide out the gcd, orient as $a+b=c$, and put $R=\operatorname{rad}(abc)$. Then `exactTriple` proves that a coprime triple exists with $v^2,du^2\le4c$ and
$$
  \text{failure}\quad\Longleftrightarrow\quad
  R^2\mid (2vqd)^2o\,u.
$$
Indeed every odd prime dividing $u$ survives division by the gcd. A simple primitive prime cannot divide $v$, by $V_n^2-4Q^n=DU_n^2$ and coprimality with $2Q$. Thus it cannot acquire a spurious second copy from $2vqd$. These arguments work with no ABC bound. Replacing divisibility by a real inequality loses the converse, as illustrated in [MarginAudit28](MarginAudit28.lean).

## A smaller numerical budget

[Normal28](Normal28.lean) gives the numerical estimate for $n>30$. It applies to every failure of exact multiplicity one, with no factor of $n$ in the cost. The previous estimate for odd-multiplicity failures was $R^2\le (4vqd)^2o\,n\,u$. The new right-hand side is smaller by a factor of $4n$. It avoids a case distinction between a square and a twisted square.

[Quality28](Quality28.lean) proves a normalized bound at every $n>3$ under failure. If $v$ is even, its prime support already includes 2, so the factor $2v$ in the budget can be shortened to $v$. If $v$ is odd the common divisor is one, and $v^2\le c$. In both cases the trace contribution to $R^2$ costs at most $4c$. Thus $R^2\le4c(qd)^2ou$. Squaring and using $du^2\le4c$ gives
$$
  R^4\le64c^3q^4d^3o^2.
$$
This retains the joint dependence on $d$ and $o$, which is useful when estimating $\sqrt d\,o$ directly.

[Height28](Height28.lean) shows that any common upper bound $H$ on the moduli of the two characteristic roots satisfies $H^2\ge2$. Otherwise $|Q|<2$, $|P|<3$, and $|V_6|<16$. The remaining integer pairs contradict either this trace bound, nonzero discriminant or $U_3\ne0$. This floor is independent of the index and any effective ABC parameters.

Finally [Strong28](Strong28.lean) applies the existing rational ABC theorem to the enlarged budget. At every $n>30$ even a failure of **exact multiplicity one** forces $|P|\le 2\,\mathrm{volume}(n)$ and $|Q|\le\mathrm{volume}(n)^2$ with the unchanged explicit integer function in [CoefficientBox](CoefficientBox.lean). The proof weakens the new estimate to reuse that bound. The coefficient cap remains very large and leaves open the existence of failures inside it.

## Reproduction

Use the pinned Lean toolchain and the compiled CoefficientBox dependencies on LEAN_PATH. The theorems above are in `Granville.RationalTriple`.

~~~sh
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for name in Height28 Normal28 Exact28 Quality28 Strong28
do
  lean -o "$out/$name.olean" "$name.lean" || exit 1
done
~~~
