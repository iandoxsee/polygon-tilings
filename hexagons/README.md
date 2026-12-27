# Equal areas in a triangular-lattice hexagon

[Érika Roldán's Sophie Taeuber-Arp problem](https://arxiv.org/abs/2612.12915v1) asks for equal-area, pairwise noncongruent convex polyiamonds in a regular hexagon. Each piece is a union of elementary triangles of the same lattice. Reflections count as congruences.

**Proposed classification.** Up to board symmetries, scaling and relabelling, there are five equal-area layouts with five pieces and eighteen with six pieces. All contain a repeated shape. The point here is to count layouts even when shapes repeat. The impossibility of a perfect five- or six-piece layout also follows from work in [CazzoKenny’s project](https://github.com/cazzokenny/Sophie-Taeuber-Arp-Problem/tree/952d5c197c56f110d399c18fba54216a2f2ef821). Its Study 01 reports a computer-assisted minimum of nine pieces. The project describes its Lean lower bound separately as seven.

| Pieces | Proof | Data | Most distinct shapes | First side attaining that many |
|---|---|---|---:|---:|
| 5 | [Network and algebra argument](five-piece-argument.md) | [Coordinates](five-layouts.txt) | 4 | 1,120 |
| 6 | [Network and algebra argument](six-piece-argument.md) | [Coordinates](six-layouts.json) | 5 | 24 |

The [six-piece viewer](six-layouts.html) works offline after download. Coordinates are expressed in two unit directions at 60°. The listed side length is the smallest integral scale of that layout.

## Independent checks of other work

Run `python3 nine.py` to test the twelve constructions in [Study 02, §2](https://github.com/cazzokenny/Sophie-Taeuber-Arp-Problem/blob/952d5c197c56f110d399c18fba54216a2f2ef821/research/papers/02.pdf). The code clips the published inequalities in axial coordinates. It verifies nine noncongruent pieces of area 169,344 in each board of side 504 and distinguishes the twelve boards up to symmetry. It proves neither minimality nor completeness.

The [three-piece argument](three-piece-argument.md) is an alternative derivation of a known result. [Roldán’s updates](https://github.com/ErikaRoldanRoa/sophie-taeuber-arp-problem) list earlier proofs. The four-piece defect questions have a [reported general solution](https://github.com/Destopirow/sophie-taeuber-arp-four-pieces). For a small independent check compile `g++ -std=c++17 -O3 four.cpp -o four` and run `seq 2 100 | awk '{print $1,2}' | ./four 20000000`. The only hit is side 12. The final column on standard error distinguishes exhaustion from an incomplete search marked “open”. This solver covers defect at most two for the indicated side range. Every area differs from the mean by at most 3/2. It enumerates tight axial bounds on convex pieces, labels cyclic side lengths up to reversal and rotation, and branches on a corner sector still uncovered.

## Two different checks

Run `python3 witnesses.py` in this folder to check the 23 examples with standard Python. The verifier checks convexity, lattice directions, area, containment, separation, congruence classes, scale and distinct board orbits. Separation and equal total area give exact coverage. These checks establish existence of the listed partitions. Exhaustion additionally requires the mathematical reductions and the searches.

For the classification, use Python 3.10 or newer, SymPy 1.14.0, Bash, g++ with C++17, and diff. With those tools available run

```sh
bash check.sh
```

The script rebuilds the data in a temporary directory. It compares the five-piece coordinate list, then the six-piece networks, bounds, rational solutions, catalogue and fixed-side results. The two six-piece algebra runs share the network generation and pruning stages. A separate exact-cover search checks the six-piece catalogue through side 60. The unbounded conclusion needs review of the reductions in both proofs.
