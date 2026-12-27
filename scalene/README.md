# Congruent scalene triangles in an equilateral triangle

The [proposed classification through 134 pieces](argument.md) allows exactly the counts 2m² and 6m². Sections 1–3 cover the computer-assisted argument. Sections 4–5 are separate mathematical arguments and require no software.

Using [Bonfioli’s external 135 exclusion](https://github.com/ElVec1o/erdos634_primes_and_N200) extends the range through 159. See the [separate 60° construction](threshold.md) for an application of Harries’s argument to a different angle.

## Verification

On a little-endian Linux system with Bash, Python 3.8+, gzip and g++ with C++17, __int128 and the undefined-behavior sanitizer, run the following in this directory.

```sh
bash run.sh check
```

This enumerates the ten non-right candidates with `candidates.py`, compiles only `replay.cpp`, and replays the ten compressed proof trees with assertions enabled. Allow around 140 MB of temporary disk for the largest uncompressed tree. Compare output with `replay-log.txt`. The shape classification and divisibility theorem cited in the note are mathematical inputs, outside this check.

## Optional experiments

- `bash run.sh regenerate` builds the generator `segment_search.cpp`, searches each case and checks each resulting tree before replacing its compressed copy. See `proof-log.txt`.
- `bash run.sh relaxed` reruns the three targets for 96 and 105 without any blocked-length pruning. It also changes some search choices. This run takes longer, uses the generator alone and produces no proofs. See `relaxed-log.txt`. Compare search sizes as a guide only.

The code is scoped to these fixed cases. A search result of `open` means the search exceeded its node budget. An assertion failure is a failed check. Neither establishes an exclusion.

## Proof files

Each file in `proofs/` is named a-b-c-X.bin.gz, where c is opposite 60° or 120° and X is the board side. Gunzip to get a preorder stream of records, each eight signed 64-bit little-endian integers.

    P_x  P_y  u_x  u_y  v_x  v_y  B  E

The first six entries use the basis (1,0), (1/2,√3/2) with scale S = c⁸. The board has axial vertices (0,0), (X,0), (0,X) before scaling. P is the apex of an empty sector from unit direction u to unit direction v counterclockwise. B and E are unscaled integer lengths along u and v respectively, with zero disabling that length test.

Each node supplies only a geometric claim. The verifier reconstructs and checks the claim, then deduces how many children must follow. It tries the permutations (d,e,f) of (a,c,b) in ascending lexicographic order, with d on u, e along the other incident side and f opposite P. At the root it fixes d = b by reflection only in the 60° rows. Every surviving placement requires one recursively checked child. A valid file ends exactly when the root's subtree has been consumed.
