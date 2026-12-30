# Independent finite-field checks for the four relative unit calculations

Run `python3 audit_orbit_index.py` with Python 3.10 or newer, without optimization. See [the recorded output](audit-orbit_index.txt) and [the argument being tested](orbit_index.md). This script uses self-contained code for binary elimination and cyclotomic polynomials, following [the earlier composite audit](audit_composite_halves.py). It imports no code from the primary calculation.

**Scope.** All eight relative unit ranks, all sign prefixes, the branch collision conditions, and the resulting twenty genus-two tests agree with the primary calculation. Code 4 denotes the center at infinity. Code 3 is an extra consistency check outside the Lucas application. The audit assumes the relative regulator, global descent and [local tangent arguments](local-audit.md). It does not formally verify those proofs.

## Different coordinates and lifts

For these conductors the order $m$ of two modulo $N$ equals its order up to sign. Every irreducible factor of $\Phi_N$ modulo two has degree $m$. The script isolates one by splitting with traces of powers. For a root $w$ of that factor, take $w^k$ for one $k$ per orbit of multiplication by two up to sign. These give separate coordinates for all dyadic places of the real field. At $N=1365$, for example, the residue ring becomes 24 copies of the field with 4096 elements.

At each place write $z=w^k$ and $R(a)=1/(1+z^a)$ when the denominator is nonzero. Direct expansion of the digit for a difference of two monomials gives $L(\zeta^i-\zeta^j)=R(i-j)$. It follows that
$$
 L(C_{N,a})=R(ah)+R(a),\qquad
 L(\eta_i-\eta_j)=R(i-j)+R(-i-j).
$$
Indeed a root of unity contributes zero and the trace difference factors as $(\zeta^i-\zeta^j)(1-\zeta^{-i-j})$. The first formula here uses all $1\le a\le (N-1)/2$, including nonunits modulo $N$ to cover smaller conductors. The sign is the sign of the sine quotient, evaluated by residues modulo $2N$. The script checks the prescribed subset for independence and takes a fresh basis from the entire set. This gives two independent ways to produce the same moving span.

## Local tests

The script orders real roots with integer comparisons, then cross-checks each order numerically with cosines. No floating point values enter the matrix. It computes digits of root differences and center coordinates by factorization. At a finite center $z_0$ the relevant expression is
$$
 x_0-e_i=\frac{B(\eta_i-z_0)}{(z_0-\eta_f)(\eta_i-\eta_f)}.
$$
At either even center the digit of $\eta_i-z_0$ is constant, so it cancels against the corresponding term at $f$ up to the negative sign.

Each dyadic place uses a separate deterministic sample of smooth abscissas. For each one the script starts with a square lift and solves the single linear equation making the sum of the five digits vanish, as in [the orbit calculation](orbits.md). It verifies that the tangent rank is $2m-4$ at **each** place. The chosen samples only witness ranks and no probability estimate enters the argument. It tests the deep direction before adjoining the individual center columns, checks their sum and rank, then tests the shallow direction with these columns included. The recorded ranks and exclusions are finite binary linear algebra results.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, computation and writing.
