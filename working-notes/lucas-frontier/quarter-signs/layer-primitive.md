# An exact Lean criterion for the primitive part

[Lean proof](LayerPrimitive.lean) · [Independent audit](check_layer_primitive.py) · [Coefficient window](check_single_odd.py)

For arbitrary integer $P,Q$ define $U_0=0$, $U_1=1$, $U_{k+2}=PU_{k+1}-QU_k$. At **any positive index** $n$ with $U_n\ne0$ put
$$
 A=|U_n|,\qquad
 W=|P^2-4Q|\prod_{q\mid n,\ q\ \mathrm{prime}}|U_{n/q}|.
$$
Start at $R=A$ and replace $R$ by $R/\gcd(R,W)$ until the gcd is one.

**Theorem, checked in Lean 4.24.0 with Std.** The resulting $R$ is nonsquare if and only if a prime outside the discriminant first divides $U$ at $n$ and occurs to odd order. This requires no coprimality, sign, root-ratio, index-shape or coefficient-size assumption. The check does not need a factorization of $U_n$.

## What the formalization proves

* `addition` gives the Lucas addition formula by induction. `adj` excludes simultaneous neighboring zeros modulo a prime away from the discriminant. If that prime divides $Q$, even one positive-index zero forces it to divide $P$ by working back along the recurrence.
* At a zero $d$ of the recurrence modulo that prime, `drop` proves that $d+j$ is a zero precisely when $j$ is. `firstLaw` obtains the least positive zero as a divisor of every other zero. If it is a proper divisor of $n$, some prime divides its cofactor in $n$, giving a zero at $n/q$. This proves `maximal` and then `avoid`, which identifies precisely the primes that can survive the weight $W$.
* `wash_preserves` shows that every power of each surviving prime has unchanged divisibility. `wash_complete` proves that $A$ iterations always suffice, stopping early at gcd one. This large bound is unnecessary for an individual certificate. The proof also establishes the nonsquare criterion for odd valuations from first principles, using the usual positive-prime definition by divisors.
* `witness_iff` accepts any complete list of prime factors of the index, with repetitions allowed, and any iteration budget reaching gcd one. `complete_test` removes the iteration premise. `certify` constructs the complete list by bounded enumeration, uses a linear recurrence evaluator proved equal to $U$, and checks the residual after a given number of steps. `certifyGap` accepts a consecutive-square bracket as an executable nonsquare certificate.

These are statements about first occurrence and exact divisibility of the integer sequence itself. Neither a cyclotomic reduction nor arithmetic hypotheses from the paper drafts are inputs to these implications.

## The cutoff boundary

For $(P,Q)=(1,2)$, the root ratio has trace $P^2/Q-2=-3/2$ and hence cannot be torsion. The Lean kernel verifies the following examples by `decide +kernel` applied to the arithmetic premises of `certify` or `certifyGap`.

| $n$ | $U_n$ | $W$ | Divisions | $R$ | Witness exists |
|---:|---:|---:|---:|---:|:---|
| 30 | −24475 | 34265 | 2 | 1 | No |
| 31 | −7193 | 7 | 0 | 7193 | Yes |
| 36 | −84915 | 26775 | 2 | 37 | Yes |
| 60 | −246928275 | 4833934875 | 1 | 59 | Yes |

Thus 30 cannot be included in the proposed universal range. The examples above 30 include one and two odd primes in the support. They do not prove the proposed universal upper cutoff.

The audit compares the result to removing all factors shared with the product of **every earlier term** and the discriminant, using modular powering with an exponent at least the maximum possible multiplicity. It also checks the witness definition by direct trial factorization for terms of absolute value below ten million. It runs 30,674 cases with $1\le |P|,|Q|\le10$, stopping before the first zero in each recurrence. The earlier 1,943,580-case Python window in [Detection](detection.md) uses the same mathematical filter with each weight factor separately. Only the general equivalence and the four displayed instantiations have been checked in Lean here.

## Reproduce

~~~sh
lean -DwarningAsError=true LayerPrimitive.lean
python3 check_layer_primitive.py
~~~

The printed dependency lists contain only `propext`, `Classical.choice` and `Quot.sound`. The file uses neither native evaluation nor admitted proof steps.
