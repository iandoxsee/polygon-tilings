# Replaying the twelve two-orbit calculations

The [second implementation](audit_twelve.py) replays the relative unit ranks, prefix tests and dyadic curve calculations in [the twelve-support draft](twelve.md). It shares the paper proof, input choices and descent criteria. Like [the previous field audit](audit-orbit_index.md), it works one dyadic place at a time. In particular the primary program's trace power basis calculation in a product algebra is replaced with arithmetic at explicit roots of unity in finite fields.

Run `python3 audit_twelve.py` with Python 3.10 or later. Compare [the second output](audit-twelve.txt) with [the first](twelve.txt). Code 4 means the center at infinity. All twelve rows give the same projected ranks and surviving prefixes. All 48 curve calculations agree on global, torsion and tangent ranks and on both depth results.

## Changes to the second implementation

Let $m$ be the order of two modulo sign at conductor $N$. If $2^m=-1\bmod N$, an $N$th root lives in the quadratic extension of the desired residue field. The code uses a degree $2m$ irreducible factor of the binary cyclotomic polynomial in this case, and degree $m$ otherwise. In each case irreducibility follows from the order of two modulo $N$. It constructs the $m$ powers starting at the constant one of the trace of that root, verifies linear independence and uses them to encode real subfield elements. It solves Artin–Schreier equations in that subfield. In particular the equations are never tested merely by solvability in the larger field.

For genus $g$ the tangent vector at $x$ has $g$ entries proportional to $1,x,\ldots,x^{g-1}$. The forbidden real signs use the first root and $g$ pairs among the remaining $2g$ roots. All curve ranks scale accordingly. The real ordering is computed by integer comparisons. A cosine calculation only checks that order. The odd places tested are those where a branch difference vanishes. In particular a collision through $i+j$ can occur over a prime away from the active multiplier, and one checks the decomposition-group condition there too.

This replay does not check the six splitting-prime arguments, the cubic class calculation, or the underlying arithmetic and geometric proofs. See [the original script](twelve.py) and [the cubic script](cubic183.py) for those finite calculations. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the checks.
