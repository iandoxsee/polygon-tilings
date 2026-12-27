# Six exploratory tiling notes

These six investigations extend the [main collection](../README.md). They are earlier-stage drafts. [Read the beginner walkthroughs](../WALKTHROUGH.md#six-explorations). The proposed proofs have not been independently refereed and no claim of priority is made.

| Note | Main progress | Open issue |
|---|---|---|
| [Polygonal Spectres](spectre.md) | A sufficient condition covering all single turns strictly between 0° and 90° on simple oriented replacements | Independent review of the exceptional 60° case |
| [Heptagon](heptagon.md) | Four lengths at most for one ring, [three for two rings](second.md) | 22 of 33 four-length patterns and partial contacts |
| [Triangular stones](stones.md) | A tree criterion and an anchored parity reduction | Eventual divisibility by four |
| [Square sizes 1–6 and 1–7](squares.md) | 31 and 34 classes, plus a [sliding criterion](sliding.md) | Other sets of lengths |
| [Benzels](benzels.md) | Count fixed by rotation at k = 5, giving the full residue modulo three | Independent computation at order five |
| [160 triangles](contacts.md) | At least 58 split contacts required | Existence or exclusion |

Run the short checks with Python 3.10 or later, with assertions enabled.

```sh
python3 stars60.py
python3 heptagon.py
python3 heptagon.py --four
python3 second.py --four
python3 stone_tree.py
python3 strip.py
python3 six-squares/verify.py
python3 six-squares/verify.py --seven
python3 contacts.py
```

For the separate C++ calculation and its memory requirements see [benzels.md](benzels.md).
