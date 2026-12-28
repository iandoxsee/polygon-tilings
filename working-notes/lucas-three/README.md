# Odd Lucas coefficients with $C\equiv3\pmod4$

[Read the draft (PDF)](three.pdf) · [Mathematical source](three.md)

**Lean update.** [The proof at 25 and 50](../lean/conductor25.md) now connects the recurrence to both square exclusions, assuming the principal ideal property of the degree-ten ring. See [the exact statements](../lean/statements.txt) for the hypotheses.

Start at 0 and 1, then form each term by adding $P$ times the preceding term and $C$ times the one before that. A prime appearing for the first time with **odd exponent** prevents that term from making a square when multiplied by any selection of earlier terms.

For coprime odd $P>0$ and $C\equiv3\pmod4$ with $P^2+4C>0$, the draft proposes that every index from **11** onward has such a prime. Among indices greater than two, only 3, 6 and 10 can fail. Each occurs in an actual example.

| Parameters | Index | What happens |
| --- | ---: | --- |
| $(1,3)$ | 3 | $U_3=4$ |
| $(3,-1)$ | 6 | $U_6=144$ |
| $(5,19)$ | 10 | $U_{10}=U_5\cdot155^2$, so $U_5 U_{10}$ is square |

The proposed proof exchanges two character tests from the earlier work. Section 7 includes an elementary argument at 12. Section 8 reduces all square products of distinct positive-index terms to 16 tests and gives a classification for the companion.

**Review status.** This is a research draft with substantial dependencies on the [Fibonacci](../fibonacci/) and [Lucas](../lucas/) drafts. It needs independent checking, particularly of the global sign arguments and the field calculation at 50. The [Lean package](../lean/README.md) checks the local obstruction at 50 and the substitution for odd coefficients. The [audit](../lucas/audit/audit.md) describes the correction to the older paper for even C, outside this family. No priority claim is made. The project used Astra 6.3 extensively, with further mathematical, computational and drafting assistance from ChatGPT and Codex.

## Reproduce the evidence

Run Python 3.10 or later from this folder with assertions enabled. No external packages are needed.

~~~sh
python3 characters.py
python3 products.py
python3 direct.py
~~~

The matching text files record the expected summaries. The scripts check local Jacobi symbols, products against floor sums, and actual first appearances respectively. The direct scan covers 1,690,078 terms across 9,761 sequences. Its largest index is 512. These checks are finite.

To rebuild the PDF, use Pandoc and XeLaTeX.

~~~sh
pandoc -s -f markdown+tex_math_single_backslash three.md -o three.tex
xelatex three.tex
xelatex three.tex
~~~
