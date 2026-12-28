# Reviewing the all-width recurrence proposal

**Scope.** This packet covers the [manuscript](manuscript.pdf) at [revision 7c9aba5](https://github.com/iandoxsee/polygon-tilings/tree/7c9aba59c219d0fb81158f803fa918402322de22/dominoes). Ian Doxsee used Astra extensively in the mathematics, programming, verification and writing. The results are proposed for independent review. No external referee report or formal proof is claimed.

## What would refute the argument?

The central claim is that all integer relations among the positive factors come from the three identities in Theorem A. A single further relation would refute A. A collision of two different sign choices not explained by those relations could also affect the minimum recurrence in B or C. Guo and Tao gave the underlying identities and the width-13 example. The manuscript proposes completeness and the extensions to powers and cylinders. Priority and the primary cylinder literature still need checking.

~~~text
A relation
    ↓  2.1   separate characters over the field of roots of unity
a partner at each supported index
    ↓  2.2   bound the orders by one explicit modulus
a finite set of possible denominators
    ↓  2.3   exclude other orders by norm witnesses and field comparisons
nine exceptional orders
    ↓  3     solve their integer relations
Theorem A  →  4. Rectangle powers      Theorem B
           →  5. Odd cylinders         Theorem C
~~~

The separate questions about irreducibility, limiting densities and Pell factors at unrestricted indices play no role in A, B or C.

## Suggested independent checks

| Passage | Question for the reader |
|---|---|
| 2.1 and start of 2.2 | Does replacing an inactive partner preserve all the hypotheses needed later, even when the replacement leaves the original support? |
| 2.2, first prime powers | Does the normalization handle the one coefficient ambiguity? In the discrepancy test, try to find a missed case where a diagonal vanishes modulo 8 despite its half coefficient being nonzero modulo 2. |
| 2.2, integer weights | Check the treatment of the self-opposite slot at 2, the determinant parity in rank six and the cycle with nonunit coordinates modulo 343. |
| 2.2, finite searches | Compare the proof's permitted sets with the loop boundaries in both implementations. In particular, try coincident targets, an empty center and both possible residual cross magnitudes. |
| 2.3 | Verify the outside-prime criterion, especially powers of two. Check that parity comparisons take place before any potentially ramified extension. |
| 3 | Verify every exceptional conjugation with signs retained before taking log absolute values. Confirm the eliminations are over the integers. |
| 4 and 5 | Look for collisions with opposite signs, vanishing coefficients, or a face violating the stated orientation. Check the passage from complex to rational recurrence order. |

A useful report identifies the section and the specific inference that fails or needs a new lemma. For computational discrepancies, include the program version, the first differing line and a smallest failing case if available.

## Local replay

Open the PDF for the full proof. In the extracted packet directory, with Python 3.10+, Node.js 18+ and GNU C++17 installed, run

~~~sh
python3 check-manuscript.py
~~~

The command compiles in a temporary directory, runs ten checks and compares their outputs against the recorded transcript. It needs no network access. A recent run took about two minutes. The three divisor sweeps use the same mathematical reduction, so matching their output cannot certify that reduction. The example board ranks give lower bounds at selected widths only.

To inspect the text source use manuscript.md. Some links point to supporting material in the full repository. The PDF links to GitHub. Rebuilding the PDF with typeset.py is optional and additionally requires Pandoc and XeLaTeX. The packet includes a SHA-256 manifest for checking the extracted files with the usual checksum tools.
