# Which patterns can a domino count detect?

[Physics draft, seven pages](fields.pdf) · [Source](fields.md) · [Weighted recurrences, four pages](weighted.pdf) · [Source](weighted.md) · [Literature review](literature.md) · [Start with the basic model](README.md)

Suppose you can photograph a layer of tightly packed molecules. Each molecule covers two neighboring sites and can stand vertically or lie horizontally. Can you detect a weak change in the environment just by counting the vertical molecules?

## A measurement can miss a large signal

![Two tilings with equal total vertical counts and opposite left-right differences](contrast.svg)

If the change acts uniformly on vertical molecules, their total count records all the available information about its strength. But suppose a change favors vertical molecules on the left and horizontal ones on the right. Reflection reverses the change and preserves the total count. Near a symmetric starting point the count loses **all first-order sensitivity**. Subtracting the right count from the left instead captures all the information.

How large is the missed signal? At equal weights on an 8 by 400 board, our exact transfer calculation gives Fisher information of about **507** for the contrast, compared with **zero** for the total-count measurement of that same contrast. Fisher information measures sensitivity to the strength of the preference. In this calculation a unit change in the parameter adds one to the log weight of each vertical domino on the left and subtracts one on the right.

The argument applies to classical probabilities and to a [specified quantum state](quantum.md) with their square roots as amplitudes. In that state the full classical observation already reaches the quantum Fisher information. Section 2 goes further. For arbitrary positive edge weights on a tileable rectangle, checking the change produced by each two-by-two flip tells us exactly when the total count is enough. [Lean verifies the statistical identity and the implication from shared count levels](../lean/FirstPrimes/Information.lean). The geometry remains on paper.

## How fine a pattern can we see?

Change the preference in waves across the columns. A uniform field acts everywhere in the same way. At the opposite extreme it changes sign in every column.

![Response as the wave number increases for equal and optimized background weights](wave.svg)

For a pattern repeating every four columns, the predicted optimal vertical weight in the bulk is about **0.789**. At exact alternation the vertical signal disappears for every background weight. Each horizontal domino covers one column of each parity, leaving no freedom in the alternating sum of vertical counts. More generally, the response depends on which direction the measured dominoes point.

![Response to alternating horizontal seam weights on even and odd strips](edge.svg)

For a preference on the **horizontal connections between columns**, alternation instead gives a growing response. The logarithmic growth at equal weights is known. Our calculation gives an explicit size correction. At equal weights the even and odd curves approach a separation of $2\log 2/\pi$, about 0.441 per site. Section 6 also uses this fluctuation to bound the energy of a quantum excitation from above.

## What changes at the edges?

![Uniform response peak shifts for free and cylindrical boundaries](widths.svg)

For a long free strip the background weight that gives the strongest uniform response differs from one by an amount proportional to the inverse width. Wrap the rows into a cylinder and the leading shift is proportional to the **inverse square** of the circumference. For sufficiently large odd circumferences it changes sign. Section 7 also derives the competing effects of the two dimensions on a finite rectangle.

## A prediction for idealized scattering

![Projection of points at domino centers along a diagonal before and after a flip](scatter.svg)

Imagine each molecule scatters equally from its center. Along either diagonal in the first open reciprocal cell, changing the tiling leaves the scattering amplitude unchanged. Along a grid axis, the diffuse intensity per site at equal weights falls like $q^4/(128\pi)$ for small wave number $q$ in radians per lattice spacing. This calculation excludes deterministic peaks. Scattering from molecules with different orientation-dependent amplitudes can behave differently. See §8 and the [earlier diffraction literature](literature.md).

## Returning to exact recurrences

![At equal weights the recurrence is shorter at width 29 and circumference 15](weighted.svg)

The arithmetic helps determine how many earlier terms are needed to compute the next partition function or unnormalized orientation moment. Our proposed classification now covers every $k+1=2^a3^b5^c$ at positive rational weights. The only shortening is by a quarter at weight one when $30$ divides $k+1$. A separate odd-cylinder statement covers every circumference $3^b5^c\ge3$ with lengths advancing two columns at a time.

For any fixed finite list of allowed primes in $k+1$, our finiteness argument allows the weight to vary over all positive numbers with **rational square**. Only finitely many such weights can shorten the recurrence anywhere in that family. The argument supplies no practical limit for finding them. The classification for unrestricted width primes remains open here.

## Reproduce the checks

Run these commands from this folder with assertions enabled. The Python programs use only the standard library. The C++ program uses a column transfer modulo 1,000,003. The arithmetic proof also uses PARI/GP 2.17 and the earlier calculation in [small.gp](small.gp).

~~~sh
python3 boundary.py
python3 contrast.py
python3 spectrum.py
python3 scattering.py
gp -qf small.gp
gp -qf five.gp
g++ -O3 -std=c++17 cycle.cpp -o cycle
./cycle
~~~

| Program | Check | Recorded results |
|---|---|---|
| [Boundary](boundary.py) | 112 histograms by column enumeration and mode products, then numerical peak tests | [Output](boundary.txt) |
| [Contrast](contrast.py) | Common flip levels, reflected pairs and exact conditional means, then long strips | [Output](contrast.txt) |
| [Spectrum](spectrum.py) | 168 variances compared using two methods, then limits and optimized backgrounds | [Output](spectrum.txt) |
| [Scattering](scattering.py) | Center amplitudes on three finite boards at twelve wavevectors each | [Output](scattering.txt) |
| [Arithmetic](five.gp) | Four elliptic curves and four exact finite-field product counts. Check for GP errors as well as the final line. | [Output](five.txt) |
| [Cylinder](cycle.cpp) | First four moment polynomials at four odd circumferences and four weights, from finite prefixes | [Output](cycle.txt) |

The numerical tests can detect errors. The proofs of the asymptotics are analytic. The exact recurrence claims rely on the companion number theory drafts as detailed in [the paper](weighted.pdf). No claim of priority, experimental validation or end-to-end formalization is made. Ian Doxsee used Astra 6.3 extensively on the project. ChatGPT and Codex assisted with the new research, literature checks, formalization, figures and writing.
