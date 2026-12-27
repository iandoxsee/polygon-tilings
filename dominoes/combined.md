# Fewer than one unresolved prime pair in a trillion in the limit

**Further result.** A [separate analytic argument](all-powers.md) gives density one with all exponents for any fixed number of primes. The finite tests here provide a different, modular route to a numerical bound.

**Proposed computer-assisted bound.** Choose two distinct primes p and f up to X, in order. The upper limiting fraction for which we cannot certify simplicity of Stanley’s explicit domino denominator at **every** width pᵃfᵇ − 1, a,b ≥ 1, is at most

    4,003,375,577,436,160 / 7,795,049,038,141,659,807,744,000,000
    ≈ 5.136 × 10⁻¹³.

This improves the [earlier two-period estimate](density.md). Both exponents are unrestricted, simultaneously. The bound is positive. It gives no particular finite cutoff or example of a repeated root. The [separate density-one argument](one.md) fixes an exponent bound when counting prime tuples.

## How the tests fit together

Keep track of what the tests have in common. First sort the primes by their residues modulo 840. Within each box the extra factors below give independent choices of lifts by the Chinese remainder theorem.

~~~text
                    base pair modulo 840
                              │
            ┌─────────────────┼─────────────────┐
        lift by 11        lift by 13   …    lift by 41
            │                 │                 │
       count survivors   count survivors   count survivors
            └─────────────────┼─────────────────┘
                    multiply within box
                    sum over base boxes
~~~

A pair that fails to be certified may need a different witness for each test. Allowing these different witnesses enlarges the exceptional set, which is safe for this upper bound.

## Justification

Use [the shared reduction and density-zero exceptions](density.md#the-shared-reduction). Discard pairs involving any of the finitely many small primes needed below, and pairs with one prime dividing the other plus or minus one. A remaining obstruction requires a square

    L = P(u) P(upf) / (P(up) P(uf)),    u = pⁱ fʲ,  i,j ≥ 0,

where P is the Pell sequence. For any modulus N used below, u,p,f are units. We test every possible unit u.

Each test uses a list of odd primes q. The [checker](combined.js) verifies primality, computes the recurrence directly, and checks that the pair (P(N),P(N+1)) reduces to (0,b) modulo q with b a nonzero square. Then P(t+N) = b P(t) modulo q by the recurrence. The quadratic character of P(t) has period dividing N even if P itself has a longer period. The checker verifies nonvanishing for unit indices. Encode a nonsquare by 1. For a square L, the bitwise exclusive-or of the four character vectors at u, up, uf and upf must vanish.

Because P(−t) = P(t) at odd indices, changing any individual sign of p, f or u does not affect a test. Put B = 840 and use the 96 unit representatives in (0,B/2) for each base coordinate. For each pair retain the full list V of base witnesses u passing the B test. There are 426 ordered base pairs with nonempty V. The program evaluates one of (p,f) and (f,p) and doubles the weight off the diagonal. Equal residues still count since the primes themselves can differ.

For each k in the table take N = Bk. A fixed representative has exactly φ(k) lifts that are units modulo N and reduce to that representative modulo B. This convention counts one representative per sign pair. For each lifted pair count it once if some lift of some u in V passes the N test. In code the comparison is between S(u) xor S(fu) and S(pu) xor S(fpu), with S the sign vector. The table for this comparison is filled only on the two relevant lists of residue classes. For lifted p the second argument reduces modulo B to the base p times the base u.

The k are pairwise coprime and coprime to B. Conditional on the base pair, the number of simultaneous surviving lifts equals the product of these separate counts. Summing gives the numerators below. The denominators are 96² times the product of φ(k)² over all extensions so far. The prime number theorem in fixed progressions turns this exact residue fraction into a limiting prime-pair fraction. The square-class reduction and this limiting step require mathematical review.

| Added factor | Trial primes | Cumulative survivors | Fraction left |
|---:|---:|---:|---:|
| Base | 24 | 426 | 4.6224e-2 |
| 11 | 32 | 3472 | 3.7674e-3 |
| 13 | 31 | 42256 | 3.1841e-4 |
| 17 | 25 | 796768 | 2.3452e-5 |
| 19 | 29 | 16993704 | 1.5438e-6 |
| 23 | 20 | 540319264 | 1.0142e-7 |
| 29 | 27 | 19495436512 | 4.6675e-9 |
| 31 | 22 | 882589748704 | 2.3478e-10 |
| 37 | 26 | 54010748151296 | 1.1086e-11 |
| 41 | 22 | 4003375577436160 | 5.1358e-13 |

## Replay

Run `node dominoes/combined.js` from the repository root with a modern Node.js version. No external packages are needed. The prime lists are explicit witnesses. Their optimality is irrelevant. All large products and the final comparison use exact integers. The largest table period is 34,440. The recurrence and indexing calculations use integers within JavaScript's exact range, with at most 32 character bits per test.
