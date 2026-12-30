# Independent implementation of the orbit tests

Run `bash verify_orbit_audit.sh` with Python 3.10+, a C++17 compiler and an x86-64 processor supporting PCLMUL. The script builds the helper in a temporary directory, checks the three smaller-genus families and the two larger ones in parallel, and compares all lines to [the recorded output](audit-orbit.txt). To check the 163, 397 and 491 families alone, `python3 audit_orbit.py 163 397 491` requires only Python.

The [second implementation](audit_orbit.py) works in the power basis of the trace $\eta$. It computes the real-cyclotomic polynomial from $1+\sum_i\eta_i$, uses polynomial Euclidean inversion and computes Frobenius, inverse Frobenius and the Galois action by substitution. It solves the Artin–Schreier system by binary elimination. Local test points have independent seeds. For genus 22 and 28 the [C++ helper](trace_points.cpp) generates their columns by carryless multiplication and byte-table reduction in that same basis. Python checks a sample of its outputs. The code omits dependent tangent columns and verifies that the required dimension is reached.

In the pair representation of a lift $v$ modulo four, write $x=\bar v$ and $A=(\sigma v-v^2)/2\bmod2$. Addition of pairs gives $(x+y,A+B+xy)$ and multiplication gives $(xy,x^2 B+y^2 A)$. The code evaluates the entire product of the branch factors and Newton-corrects the second coordinate of the abscissa using the derivative. It computes the Kummer digits directly from the resulting lifts. The same arithmetic evaluates the actual center, including cases when the reduction of the center is singular. The [local note](local-audit.md) explains the tangent and local dimension tests.

The labels in the output record which test excluded the direction. `AS` means the first equation has no solution. `local` means the tangent lies outside the local span. `matrix` means the augmented system with the allowed global digits, real signs and applicable local choices is inconsistent. `inconclusive` means this particular test leaves the direction open. The `unit rank` column in each row counts all independent projected unit columns over all finite branch coordinates on that curve.

| Conductor | Genus | Local tangent rank | Local torsion columns | Result of the tested directions |
|---:|---:|---:|---:|---|
| 163 | 2 | 158 | 4 | All applicable directions excluded |
| 397 | 2 | 360 | 36 | All applicable directions excluded |
| 491 | 4 | 972 | 8 | All applicable directions excluded |
| 277 | 22 | 2904 | 132 | Deep directions at 0 and at the matching choice of ±2 remain |
| 349 | 28 | 4816 | 56 | Same two deep directions remain |

This is a check of the binary tests for the indicated orbit pairs. At 277 and 349 the second orbit starts at 5 and 2, respectively. Validity of the global projection, construction of the orbit curve and applicability of the arithmetic criterion are separate proof obligations. In particular the computation does not establish a universal theorem at the two larger genera.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, computations and writing.
