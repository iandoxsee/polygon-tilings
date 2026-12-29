# Lucas research checkpoint after the height arguments

The goal in [Granville, §7](https://arxiv.org/abs/1212.6306) is a threshold for each fixed sequence and **all** subsequent indices. We require coprime nonzero coefficients and a nontorsion characteristic-root ratio. We ask for a new prime outside the discriminant with odd valuation. A threshold independent of the sequence would be stronger. The analogous question for Lehmer sequences goes beyond the Lucas formulation.

## What to check first

* [One large prime](free-prime.md) gives an effective threshold at $Mp$ for each fixed $M$, and two slowly growing ranges, with either sign of the discriminant. [Three trace roots](trace-height.md) gives a separate uniform inequality when the coefficients also vary. [Common exponents](gcd-height.md) adds a logarithmic-form estimate at a fixed place to handle a varying common power. Each is a paper proof for review. Recheck the old part at primes over the index, the choice of place when $|u|=1$ at infinity, and all dependence on the field degree and exponent.
* The [Jacobi comparison](shifted-jacobi.md) avoids the earlier [finite elimination](trifast.md) at $3pq,6pq$ and restricts failures when the cofactor has more primes. This branch assumes $Q\equiv2\bmod4$ and $P^2<4Q$. The corrected upper-right character in table (3) is one. At $q\equiv1\bmod8$ a negative factor does **not** force a negative character, so the auxiliary conclusion there is modulo 4 only. A rational angle in the audit passes selected signs for composite $m$. The [quadratic reconstruction](decode3.md) is a separate reduction for ordinary targets. Its finite checks do not prove inconsistency for all primes.
* [Lean results](heights-lean.txt) include the local order reduction and the exact factor of 3 conditional on the signed square, local criterion and returning-prime inputs. The shifted comparison, height arguments and derivation of the full local criterion are outstanding.

## The main obstruction

Write $R=\operatorname{rad}(n)$, $w=n/R$ and $u=\alpha/\beta$. At $n=p^2$, dropping the prime from the cyclotomic field costs the ramification from $u^p-1$ and gives only $\log n\ll p$ for a fixed sequence. At $n=pq$ with comparable primes the remaining cyclotomic degree is already large. Keeping both primes increases the degree further. Sharper numerical constants cannot remove either loss.

A direct target is the quotient
$$
 \frac{u^{p^2}-1}{u^p-1}=\Phi_{p^2}(u).
$$
At a failure the quotient is a square up to fixed $S$-unit classes for large $p$. Indeed outside the fixed bad set the only possible old prime is $p$, requiring reduced order one, hence divisibility of $u-1$ at a prime over $p$. Work with the quotient before adjoining any square root of the numerator. Look for a fixed-degree height or simultaneous local obstruction that retains the cancellation at the lower factor. The analogous two-prime quotient is $(u^{pq}-1)(u-1)/((u^p-1)(u^q-1))$, where a returning prime can remain. The [existing prime-power](digits.md) and [two-prime](transport.md) proofs under the restricted coefficient hypotheses are useful controls.

## Reproduce

Run from this directory with Python 3.10+, SymPy and the [Lean project](../../lean/README.md) available.

~~~sh
python3 -B audit_height.py
python3 -B audit_shifted.py
python3 -B audit_triple.py
python3 -B decode3.py
bash verify_heights.sh | diff - heights-lean.txt
~~~

The checks include 18,976 order cases, 170 removed-prime polynomial identities, 43 old and 614 new prime valuations, 112 Jacobi parameter sets and 96 separate returns, 4,209 recurrence examples per parity and 958 reflected cutoffs. The examples at index 30 with $(A,Q)=(4,-1),(1,8)$ give $31^2,29^2$ respectively, so an unconditional threshold of 30 inclusive would fail.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, code and exposition. Independent external review is pending.
