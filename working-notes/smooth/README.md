# Why a fixed list of index primes changes the problem

[Reader's guide](../reader-guide.md) · [Finiteness proof](smooth.pdf) · [Source](smooth.md)

Choose a finite list of primes allowed to divide the index. For example, allow every $2^a3^b5^c$. The exponents can grow without bound. You may also ignore an arbitrary fixed finite set of primes when looking for a primitive prime of odd multiplicity.

**Proposed result.** Across all nondegenerate coprime parameters there are only finitely many failing parameter-index triples beyond 12 for Lucas sequences with $|Q|$ square, beyond 18 for general Lucas sequences, and beyond 30 for Lehmer sequences. This includes negative discriminants. Even without ignoring any prime there are infinite families of failures at the three endpoints when the relevant index primes are allowed. Section 4 gives a version for divisibility of the valuation by any fixed integer $k\ge2$.

![Five distinct linear forms suffice to produce a genus-two curve](five.svg)

The proof uses Faltings' theorem. It gives no explicit final exceptional index. The examples at the endpoints show why a smaller uniform finiteness boundary would fail. For selected arithmetic in §5 run `python3 examples.py` with assertions enabled. [The script](examples.py) checks the totient cutoffs, three point doublings and substitutions. The proof of infinitude and the upper bounds are in the paper.

This proposal is independent of the longer sign arguments. It awaits mathematical review. The project used Astra 6.3 extensively, with additional work by ChatGPT and Codex.
