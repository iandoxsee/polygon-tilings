# Matching signs at the finite places

**Update.** The [complete theorem](gap-theorem.md) discharges the remaining inputs described in this intermediate step.

The sign of a square root at a prime above two can be hard to read from a congruence. Both choices may agree modulo two. A rescaling gives enough extra divisibility to choose one without constructing a convergent power series.

![At T equal to 6, minus 59 differs from 5 by a multiple of 64 and from minus 5 by twice an odd number.](gap-branch.svg)

This extends the [global height calculation](gap-lean.md). The [degree-one theorem](GapLinear.lean) is complete. For higher degree the [main theorem here](GapBridge.lean) still takes a bounded approximation and an estimate at the infinite places as inputs.

## Degree one

Let $z,c,y$ belong to any number field, $z\ne0$. For nonzero integers $m,a$ suppose $c^2=m$ and $y^2=m+az$. With $H,\eta$ defined in the [height argument](height-gap.md), `linear_height` proves
$$
 H\eta\le 3+\log_2\max(|m|,|a|).
$$
In particular if $m=\pm1$ and $a=\pm1$, $H\eta>3$ precludes such a square. The square root of $m$ has to lie in the given field. Passing to a larger field may change $\eta$.

Put $L=\max(|m|,|a|)$. The two factors $c-y$ and $c+y$ have sum $2c$ and product $-az\ne0$. At a finite place at least one has absolute value at least $|2c|_v$. For the other sign, multiplying the error by $|2c|_v$ therefore bounds it by $|z|_v$. At infinity use the ordinary modulus. The larger factor has modulus at least $|c|$, so the corresponding bound is $2L|z|$. For either sign, $|c|^2\le L$ and $|y|^2\le L(1+|z|)$ give $|2c(c\pm y)|\le 8L\max(1,|z|)^{1/2}$. Summing with the heavier sign proves the claim.

## An integral substitute for local power series

For $F(0)=m\ne0$, take the signed $q=4m$ and write $F(qT)=m+qTL(T)$. We need a polynomial resembling the square root of $F(qT)/m$. Write it as $1+2TW$. Squaring reduces the equation to $W=L-TW^2$. Start at $W_0=0$ and iterate
$$
 W_{j+1}=L-TW_j^2,\qquad G_s=1+2TW_s.
$$
Each step gains one power of $T$ because the difference of successive squares contains the previous difference. [GapTrunc.lean](GapTrunc.lean) proves in $\mathbb Z[T]$ that
$$
 mG_s^2-F(qT)=4mT^s J(T)
$$
for some integral $J$. One spare power of $T$ may be absorbed in $J$.

Assume $y^2=F(z)$ and $c^2=m$. At a finite place with $|t|_v<1$, $t=z/q$, we have $|G_s(t)|_v=1$. The two factors $cG_s(t)\pm y$ have product of absolute value at most $|2c|_v^2 |t|_v^s$. One has absolute value at least $|2c|_v$ by their sum. Thus the other has absolute value at most $|t|_v^s$, including above two.

Suppose $A(qT)=q^r U$, $B(qT)=q^r V$ with $U,V$ integral of degree at most $r$, and $U-G_s V=T^s D$ with $D$ integral. For $s=r+k$ [GapFinite.lean](GapFinite.lean) now proves that at a small place one sign gives
$$
 |cA(z)-\sigma yB(z)|_v |q|_v^k \le |z|_v^{r+k}.
$$
When $|t|_v\ge1$ and $|z|_v\le1$, bounding $U,V$ by $|t|_v^r$ works for both signs. The file also proves the ordinary bound for either sign at every finite place.

## The exact relation and remaining input

If $cA(z)-\sigma yB(z)=0$, then $z$ is a root of $P=mA^2-FB^2$. When $B\ne0$ and $F$ has an odd-multiplicity complex root, the multiplicities on the two sides of $mA^2=FB^2$ would have opposite parity. Thus $P\ne0$. The checked steps are [multiplicity and coefficient one-norm estimates](GapSize.lean), the [height of an algebraic root](GapRoot.lean) and the [bound in bits](GapExact.lean).

For $d\ge2$, $r$ as in the paper and $k=r-d+1$, `prepared_gap` yields $H\eta^2\le d(3(1+C)+\rho)$ from the stated square identities, an odd root, degree at most $d$, nonnegative $C,\rho$ and `Prepared` at positive gap. The latter requires the above integral approximation with $B\ne0$ and $\deg A,\deg B\le r$, the coefficient bounds in `CoeffBounds` and [ordinary archimedean estimates](GapNormal.lean). Explicitly each infinite place needs a choice of sign such that, for both nonzero candidates $Z=cA(z)-\sigma y B(z)$,
$$
 |Z| |q|^k\le 2^E\max(1,|z|)^{r+d/2},
$$
and the matching candidate at $|z|\le1$ must satisfy $|Z||q|^k\le2^E |z|^{r+k}$. These are ordinary moduli, including at complex embeddings. The formalization derives the normalized logarithmic estimates and the global comparison. It does not yet derive `Prepared` from the polynomial alone.

Rebuild from the sieve directory with the [script](verify_gap_branch.sh) and the adjacent Lean project.

```sh
bash verify_gap_branch.sh | diff - gap-branch.txt
```

The [recorded Lean output](gap-branch.txt) includes [axiom checks](GapBranchChecks.lean). The platform in the version banner may differ. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and formalization. Independent review of the paper and alignment with the formal statements remains welcome.
