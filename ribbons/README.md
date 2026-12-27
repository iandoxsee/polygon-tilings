# Why a finite bottom row can block a tiling

Work with edge-connected unions of whole square-grid cells. All eight grid orientations are allowed. A **monotone ribbon** is the set of cells visited by a path whose steps are right and up. Count a turn whenever the step direction changes.

**Claim.** Every monotone ribbon with at least two turns tiles the plane by translations. It cannot tile any finite rectangle, any half-strip of finite width with one closed end, or any integer enlargement of itself by a factor greater than one.

This includes the entire two-bend family $R^a U^c R^b$ with $a,b,c\ge1$. The cases $b=c=2$ suggested the question. For the lattice conventions and related shape classifications see [Raychev, §§2–3](https://arxiv.org/abs/2609.13641v1).

![A two-bend ribbon and the collision forced by two neighboring contacts](contact.svg)

[Dahlke’s Gun theorem, §1](https://github.com/eklhad/trec/blob/master/theorems/gun) already notes propagation along the floor for the two-row, opposite-corner case. The argument below allows mixtures and larger spans.

## A more general obstruction

A tile is **orthogonally convex** if its intersection with each row and each column of cells is empty or an interval. Suppose both its top and bottom rows are strictly shorter than its bounding width, and both its left and right columns strictly shorter than its bounding height. These four tests are invariant as a set under the allowed orientations.

Consider any finite collection of such tiles. Let $H$ be their largest span in either direction, measured in cells. A board lying in $y\ge0$ whose first $H$ rows are the same nonempty finite interval cannot be tiled, even with arbitrary mixtures of the collection.

**Proof.** The tiles meeting row zero partition it into intervals. Each such tile must extend to the right or left of its interval somewhere above the base. Point an arrow in one such direction. The first arrow must point right and the last left because these tiles lie entirely within the first $H$ rows. A single interval is already impossible. Otherwise some adjacent pair points toward one another.

Let the left interval end at $x$. The left tile has cells $(x,h)$ and $(x+1,h)$ for some $h>0$, since a path of adjacent cells crosses the gap between the columns. Column convexity fills $(x,0)$ through $(x,h)$. The right tile likewise contains $(x,g)$ and all cells from $(x+1,0)$ to $(x+1,g)$ for some $g>0$. If $h\le g$ both tiles contain $(x+1,h)$. If $g<h$ both contain $(x,g)$. Both conclusions contradict disjointness. ∎

For a rectangle shorter than $H$, the proof works unchanged because all its rows are the same interval. Orient a half-strip with its finite closed end at the bottom. Finally, a tiling of a $k$-fold enlargement by the original tile can be iterated by substitution to scales $k^j$. Take $k^j\ge H$. The bottom row of the original tile expands into at least $H$ identical finite rows, giving the same contradiction.

## Applying the obstruction

A monotone path visits every row and column in a single run. If its bottom row spans its full width, all right steps precede all up steps. The other three equality cases also allow at most one turn. Thus every ribbon in the claim passes all four strict tests.

For the plane, write $m$ for the number of cells. Their values of $x+y$ are consecutive, so they represent every residue modulo $m$ exactly once. Translate by every integer vector $(u,v)$ with $u+v\equiv0\pmod m$. Each grid cell belongs to exactly one translate, obtained by subtracting its unique representative.

For two turns, the [quadrant classification](quadrant.md) also settles bent strips. The accompanying program checks the hypotheses for every word through twelve steps. The proof has no length cutoff.
