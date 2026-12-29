# Independent audit of the density-one draft

**Verdict.** I found one missing range in §5, which costs less than the claimed error. With the repair below, the density-one result, the interval variant, and the proposed rate appear to follow from the quoted standard theorems. This is a mathematical review, without formal certification or a literature priority claim.

**Necessary repair, now included.** The inequalities \(n\le X\) and \(p\le X^{1-\epsilon}\) do **not** imply \(D\ge X^\epsilon/2^a\). Before beginning the dyadic summation, discard pairs with \(d=2^aD<X^\epsilon\). Across all layers together these number at most
\[
 X^\epsilon\pi(X^{1-\epsilon})\ll X/\log X,
\]
also for \(\epsilon=1/L\). Use blocks descending from \(X^{1-\epsilon}/2^a\), estimating the last partial block by its full block. Define the sieve cardinality after dropping small primes.

**Checks of the critical inputs.**

* The old-prime exclusion works with the largest prime \(p>3\). For smaller primes \(l\), the only edge case \(l=p-1\) is impossible. The sign calculation needs no size comparison between \(D\) and \(p\) once \(p\nmid D\) and the old-prime cases are removed. The class bit and Jacobi factorization work for nonsquarefree \(D\). In group-algebra notation the translate is exactly \(T^{-\log_g D}A\prod_{l\mid D}(1+T^{\log_g l})\), over distinct primes. The strict inequality on \(S\) keeps the multiplicity below that of the all-ones polynomial. The binary-weight induction checks out.
* For \(2^a\le L\), the loss \(L^\kappa\) in the angle bound is harmless since \(\log\log R\asymp L\). A Dirichlet approximant with denominator at most \(\lfloor\sqrt R\rfloor\) has error at most \(1/q^2\), as needed for Vaughan. The coprime progression has modulus \(6B\) with \(\varphi(6B)=2B\). Fixed extra rational endpoints change it only by a bounded factor.
* For small odd \(l\), Eisenstein over the cyclotomic field works because \(l\) is unramified there. Both the degree and log discriminant are polynomial in \(\log\log R\), well inside the unconditional Lagarias–Odlyzko range. The possible exceptional-zero term for the identity class carries the same inverse-degree factor as the main term. Bounding all completely split primes before dividing by the test count avoids assuming independence from angle selection.
* For intermediate primes the normalized large-sieve moment is at most \((Ck\log Z)^k\le R^{1/6+o(1)}\), since \(Z^k\ge R^2\). Dividing even the weaker \(R^{1/3}\) bound by the test count gives at most \(R^{-1/2}\) before taking the \(2k\)-th root. The resulting \(Z^{-1/24}\) error is \(o(1/B)\) throughout the range. Brun–Titchmarsh covers the remaining tail.
* The Sperner bound is uniform even for repeated increments. Positive weights suffice, and \(\log\log H\ge L-\log(2L)\) gives the claimed activation count. Passing from averages to weighted tests via Markov, retaining one marked factor in the sieve, and summing the reciprocal logarithms give the proposed \(X(\log L)^2/L^{0.02}\) rate with no need for independence across primes or blocks.
