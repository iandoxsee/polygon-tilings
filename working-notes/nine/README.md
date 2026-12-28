# Nine index families and an extension after doubling

[Reader's guide](../reader-guide.md) · [Nine families](nine.pdf) · [Source](nine.md) · [Doubling](doubled.pdf) · [Source](doubled.md)

The first paper assumes the recurrence $U_{n+2}=P U_{n+1}+H^2U_n$ with coprime positive $P,H$. It treats nine infinite families starting at all indices of totient six or eight. It proposes exactly three failures of primitive odd multiplicity.

![The exceptional cyclotomic factors are the squares of 13, 19 and 31](exceptions.svg)

Why insist on the square $H^2$? It makes the normalized trace rational. The doubled-index proof recovers a rational trace by taking an even power, allowing either sign of $C$ with $P^2+4C>0$. See the table in its first section. The [later quartic argument](../quartic/README.md) covers several rows more generally. For the shortest route to the added cases 28 and 36, use §§2, 4–6 of the first paper for conventions, factorization, descent and local uniqueness, then §§2, 4–5 of the second paper.

**Consequence for Pell.** The exceptional indices left by assertion A of [the conic comparison](../lucas-even/README.md) are all covered here. Together the arguments would give only Pell 7 and 30 as exceptions above index two on that entire conic. This inference depends on the earlier comparison. Neither calculation here assumes its sign results.

## Reproduce the finite calculations

~~~sh
python3 check.py
python3 doubled.py
~~~

Use Python 3.10 or later with assertions enabled. The [first checker](check.py) and [second checker](doubled.py) share power-basis arithmetic. Compare [first output](check.txt) and [second output](doublecheck.txt). The calculations include the reduction tables and local square classes. The rank arguments and the passage from a local obstruction to global uniqueness still require mathematical review. [Selected Lean lemmas](../lean/FirstPrimes/Lifting.lean) verify algebraic identities and two final exclusions.

Ian Doxsee used Astra 6.3 extensively in this project. ChatGPT and Codex assisted with these research drafts, derivations and checks.
