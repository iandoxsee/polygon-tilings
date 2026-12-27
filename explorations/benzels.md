# Rotation-fixed bone tilings of pentagonal-number benzels

For [Propp's Problem 1](https://arxiv.org/abs/2206.06472) take a = k(3k−1)/2, b = k(3k+1)/2. Let R count the straight-trihex tilings fixed by 120° rotation. Other orbits have size three. Hence the total equals R modulo three.

| k | a,b | R | Total modulo 3 |
|---:|---|---:|---:|
| 2 | 5,7 | 2 | 2 |
| 3 | 12,15 | 45 | 0 |
| 4 | 22,26 | 2,705,219 | 2 |
| 5 | 35,40 | 196,711,737,996,092,119 | 1 |

The first three residues agree with [A364134](https://oeis.org/A364134). The last row is a computed prediction for the residue of the full count, which remains undetermined here.

## Recurrence

Cells are triples x+y+z = 1 with each of y−x,z−y,x−z in [1−a,b−1]. Cyclic rotation acts freely. Each orbit has one representative with x > 0 and y ≤ 0 since there must be positive and nonpositive coordinates. Every bone orbit has one bone of constant z. Project its three cells to representatives. Discard repeated representatives within a projected bone, which would make its rotations overlap. Keep repeated triples arising from different bone orbits as separate choices. A rotation-fixed tiling is exactly an exact cover by the resulting triples.

Sort representatives by decreasing (x²+y²+z², x−1, −y). Process the ordered cells, starting with count one for an empty bit mask. A set bit marks a future cell already covered. If the first bit is set, shift by one. Otherwise add each available triple beginning here and shift. Equal resulting masks have their counts added. Before inserting a mask the implementation looks ahead through the next nine positions. For each uncovered position with no compatible remaining triple discard the state. If there is only one choice, occupy that triple immediately. This preserves all completions, including multiplicity. The answer is the final empty-mask count. Two-word mask equality and count overflow are checked.

## Reproduction

Use a 64-bit Linux machine with g++ and Python 3. Run from this directory with assertions enabled.

```sh
g++ -std=c++17 -O3 bfast.cpp -o /tmp/benzel-count
for k in 2 3 4 5; do
    python3 benzel.py "$k" -3 | /tmp/benzel-count 80000000
done
```

Order five uses several GB of memory and can take many minutes. It completed with a peak of 40,517,106 masks and a cumulative 3,451,036,044 output states over 450 layers. A line beginning with `stop` indicates a resource cap and supplies no answer. Orders two through four were also checked without lookahead. The order-five run still merits independent reproduction.
