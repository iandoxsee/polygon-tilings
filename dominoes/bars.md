# Straight trominoes on rectangles

**Finite computation with exact certificates.** We used Astra extensively for the calculation and this explanation. We have no general order formula or priority claim.

Cover a rectangle of $k$ rows and $l$ columns by straight bars of three cells, with both orientations allowed. Let $s_l$ count the tilings, starting at $s_0=1$. Use **every length**, including the zeros forced when three does not divide $kl$. We ask for the least $d$ such that a homogeneous recurrence with constant rational coefficients holds from index $d$ onward.

```text
A horizontal bar crosses two boundaries.  A vertical bar crosses neither.

     |   |                                    |   |
   X | X | X                                X |   |
     |   |                                  X |   |
     |   |                                  X |   |

         reachable profiles    reflection orbits    minimum order
11 rows        1,773         →         918         →       786
12 rows        1,773         →         897         →       783
```

The order decreases at 12 rows. The comparison depends on the convention about length. For 11 rows, keeping just the terms at lengths divisible by three gives order 262. Indeed the full generating function is the reduced generating function of the subsequence with $z$ replaced by $z^3$. Substitution preserves coprimality by Bézout and triples the reduced denominator degree. The certificates have nonzero last coefficient, so the reduced denominator degree is the order.

| Rows | Reachable profiles | Reflection orbits $h$ | Exact order $d$ |
|---:|---:|---:|---:|
| 1 | 3 | 3 | 3 |
| 2 | 3 | 3 | 3 |
| 3 | 3 | 3 | 3 |
| 4 | 15 | 9 | 9 |
| 5 | 21 | 15 | 9 |
| 6 | 21 | 12 | 12 |
| 7 | 117 | 66 | 54 |
| 8 | 183 | 99 | 84 |
| 9 | 183 | 99 | 84 |
| 10 | 1,071 | 546 | 474 |
| 11 | 1,773 | 918 | 786 |
| 12 | 1,773 | 897 | 783 |

## How to check the table

Run `node dominoes/bars.js` with Node.js 18 or newer. The [program](bars.js) prints the four columns above, then the number of primes used for reconstruction, the final recurrence coefficient and the largest number of decimal digits in an absolute coefficient.

1. Record two masks $a,b$ of cells occupied by earlier horizontal bars in the current and next columns. Every bit of $b$ lies in $a$. At the first empty cell start a horizontal bar or, if it fits, a vertical bar running downwards. This generates every legal filling once. For the set $z$ of new horizontal bars, the next state is $(b\\cup z,z)$. Start and finish at the empty pair.
2. Explore reachable states to obtain an integer transfer matrix. Reversing the row order in both masks commutes with transfer by reflecting each filling. The basis vector for the empty pair of masks is fixed, so the orbit count $h$ bounds the dimension needed to generate the sequence. Compute $s_0,\\ldots,s_{2h-1}$ in exact integers.
3. Use Berlekamp–Massey over several prime fields as needed and Chinese remaindering to **propose** integer coefficients $c_0=1,\\ldots,c_d$ with $d\\le h$ and $c_d\\ne0$. Test $\\sum_{j=0}^d c_j s_{i-j}=0$ in exact integers for $d\\le i<d+h$. As a sequence in $i-d$, the residual is a linear functional on powers of the same restricted matrix applied to a fixed vector. Cayley–Hamilton propagates these $h$ zeros forever. Reconstruction needs no assumed coefficient bound.
4. Separately reduce the leading $d$ by $d$ Hankel matrix $(s_{i+j})_{0\\le i,j<d}$ modulo 1,000,003. Gaussian elimination gives full rank in every case. Its determinant is therefore nonzero over the rationals. A shorter recurrence would express one column in terms of previous columns.

For related work on generating functions see [Aggarwal and Ram, *Generating Functions for Straight Polyomino Tilings of Rectangles*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Ram/ram3.html). Comparisons need to match tile orientations, permitted widths and the length convention. Which part of the difference between $h$ and $d$ has a uniform explanation remains open in this investigation.
