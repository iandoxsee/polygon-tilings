# Six exploratory tiling notes

These six investigations extend the [main collection](../README.md). They are earlier-stage drafts. [Read the beginner walkthroughs](../WALKTHROUGH.md#six-explorations). The proposed proofs have not been independently refereed and no claim of priority is made.

| Note | Main progress | Open issue |
|---|---|---|
| [Polygonal Spectres](spectre.md) | A sufficient condition covering all single turns strictly between 0° and 90° on simple oriented replacements | Independent review of the exceptional 60° case |
| [Heptagon](heptagon.md) | Four lengths at most for one ring, [three for two rings](second.md) and [13 three-length exclusions](balanced.md) | Three-length words with a singleton, fewer lengths and partial contacts |
| [Triangular stones](stones.md) | A tree criterion and an anchored parity reduction | Eventual divisibility by four |
| [Square sizes up to 8](survey.md) | 432 classes across 37 sets, [16 with nine sizes](nine.md), [sliding strips](cylinders.md) and [offset thresholds](offsets.md) and [minima through 128 offsets](offsets-128.md) | Variable ratios and more sizes |
| [Benzels](benzels.md) | Count fixed by rotation at k = 5, giving the full residue modulo three | Independent computation at order five |
| [160 triangles](contacts.md) | At least 58 split contacts, with [forced patches at equality](patches.md) | Existence or exclusion |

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
