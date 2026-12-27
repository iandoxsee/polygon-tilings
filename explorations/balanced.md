# Two full rings force a singleton among three lengths

**Proposed computer-assisted theorem.** A strictly convex heptagon with exactly three distinct side lengths, each occurring at least twice, cannot have two complete edge-to-edge rings of congruent copies. Reflections are allowed. Use the [same ring assumptions](second.md) throughout. In particular each edge neighbor of the center has a whole first ring of its own.

![The earlier walk test leaves two patterns in the group of twelve](three.svg)

“Open” here means after the [earlier walk test](three.md). That argument excludes ten of the twelve arrangements with counts 3+2+2. Here we exclude the remaining two without assuming a lower bound on the smallest angle. Including the separate ABABABC exclusion this accounts for **13 of 31 three-length arrangements**. The other 18 each have a length occurring just once. No construction for any of them is implied.

## 1. What the computer certifies

Index sides from 0 to 6 in boundary order. Vertex i starts side i. Let dᵢ be the exterior turn at vertex i in units of π, so 0 < dᵢ < 1 and Σdᵢ = 2. A central tile with the required neighbors must satisfy these inequalities in a suitable reading.

| Side lengths | Required inequalities | At least one more |
|---|---|---|
| AABACCB | d₂+d₃+d₄ ≥ 1, d₃+d₄ ≥ d₆, d₀+d₁+d₂ ≤ 1 | 3d₅ ≥ 1 or d₄+d₅ ≥ 1 |
| AABBACC | d₂+d₃+d₄+d₅ ≥ 1, d₃+2d₄+2d₅+d₆ ≥ 2 | 3d₆ ≥ 1 or d₅+d₆ ≥ 1 |

For the second word we may reflect by sending vertex i to 2−i modulo seven and swapping B and C. This preserves the word. We first show why the inequalities alone rule out closure.

## 2. Walk around the boundary

Orient the tile counterclockwise, reflecting the whole picture if needed. Put the direction halfway between the two successive C steps along the horizontal axis. Write s(t) = sin(πt). A step of length L in direction t has vertical component L s(t).

```text
                 second C
                   ↗  +x
   horizontal  ─────────────→
                   ↘  −x
                 first C
```

The arrows show directions from a common origin. The two vertical contributions cancel. The preceding A points at −x−y. Two later A steps point at u and v. The total for the A steps is therefore

    A [s(u) + s(v) − s(x+y)].

**AABACCB.** Put x=d₅/2, y=d₄, u=x+d₆+d₀, v=u+d₁ and a=d₀+d₁+d₂. The two later A steps are sides 0 and 1. The first inequality gives v ≤ 1−x. The B steps, sides 6 and 2, have directions x+d₆ and x+d₆+a. Their combined vertical component is

    2B cos(πa/2) s(x+d₆+a/2) ≥ 0,

since a ≤ 1 and 2(x+d₆+a/2) = 2+d₆−d₃−d₄ ≤ 2.

**AABBACC.** Put x=d₆/2, y=d₅, u=x+d₀ and v=u+d₁. Again sides 0 and 1 are the two later A steps, and the first inequality gives v ≤ 1−x. The B steps, sides 2 and 3, give

    2B cos(πd₃/2) s(v+d₂+d₃/2) ≥ 0,

since 2(v+d₂+d₃/2) = 4−d₃−2d₄−2d₅−d₆ ≤ 2.

**Both words.** We have 0 < x < 1/2 and x < u < v ≤ 1−x. Hence s(u)+s(v) > 2s(x). If 6x ≥ 1 then 2s(x) ≥ 1 ≥ s(x+y). Otherwise the remaining inequality gives y+2x ≥ 1. Thus 1−x ≤ y+x < 1+x and s(y+x) ≤ s(x). In either case the three A steps together rise strictly. The other steps cannot undo the rise. A closed polygon is impossible.

## 3. Reproduce the inequalities

Run `node explorations/balanced.js` from the repository root.

| Word | First-ring records retained | With reciprocal matches | Direct reading | Reflected reading needed |
|---|---:|---:|---:|---:|
| AABACCB | 503 | 322 | 322 | 0 |
| AABBACC | 406 | 266 | 230 | 36 |

The [checker](balanced.js) uses just the first two steps of the [earlier enumeration](three.md#what-is-checked).

1. Across side i choose a side j of the same length and one of its two orientations. Code 2j places vertex j at the start of side i and j+1 at the end. Code 2j+1 reverses these. The central corner and the two neighboring corners at each vertex are forced.
2. Between the free rays the other corners trace a walk on length labels. Delete loops to keep a simple path, possibly empty. Each transition uses a corner whose adjacent labels give this transition in either order. Deletion can only reduce the total angle. With three labels, at most two extra corners remain. Four distinct indices in a row are impossible since their interior angles sum to more than 2π, the three omitted angles summing to less than 3π.
3. Let c count the occurrences of each index in a retained row. Its angle condition reads c·d ≥ Σcᵢ−2. A record consists of the seven edge choices and a set of these rows. Require, separately for every central edge, a neighbor record pointing back with the same orientation bit and compatible combined rows. True rings satisfy this even when different neighbor choices require extra consistency that the program ignores.
4. To prove a bound H·d ≥ h, append the strict negation −H·d > −h. Each rejection, including those in earlier steps, is checked by adding rows with nonnegative integer weights. If the combined row is C·d ≥ b, the largest two entries of C sum to an upper bound on C·d, since the turns lie in (0,1) and sum to two. The bound is strict unless all entries agree, by moving a small amount from a smaller to a larger coefficient. Reject if b exceeds the upper bound, or equals it and either the upper bound is strict or the strict row has positive weight.

The tableau merely proposes weights. The final check recomputes every contradiction from the rows using at most seven integer weights no larger than 10⁷ and row entries of magnitude at most five. These operations are exact in JavaScript. A failure to certify leaves the record available or fails the proposed projection test. The script throws if any joint record lacks a certified reading.

This is a restricted step towards [Mann's conjecture](https://arxiv.org/abs/2612.06357v1). It does not treat subdivided contacts, and the geometric reduction and implementation need independent review.
