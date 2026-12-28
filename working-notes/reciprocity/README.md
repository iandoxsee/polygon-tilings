# One sign calculation for two odd coefficients

[Reader's guide](../reader-guide.md) · [Proof](signs.pdf) · [Source](signs.md) · [Full run](levels.txt)

Assume $P>0$ and $C$ are both odd and coprime, with $P^2+4C>0$. Write the index as $2^a m$ for odd $m$. The proposed test in §§1–4 applies for $m>3$ and does not require the older modular arguments or a principal ideal property. It gives a short proof at odd part 25, including indices 25 and 50, and then at every higher power of five.

![At 25 the multiplier 3 gives odd parity and 7 gives even parity despite being a nonsquare modulo 5](sign25.svg)

## The bounded assertion

Combining the proposed necessary condition with the [C++ check](levels.cpp) gives a primitive prime of odd multiplicity for **every odd part $5<m\le10^{10}$**, uniformly in both odd coefficients and every $a\ge0$. Section 4 also explains how to allow arbitrary higher powers of existing primes above three by taking a norm. The separate unbounded discussion in §5 uses unreviewed inputs.

~~~sh
python3 check.py
g++ -O3 -std=c++17 levels.cpp -o levels
./levels 5 10000001
./levels 5 10000000001
~~~

[The Python test](check.py) uses only standard Python and checks small instances of the floor sums and their reductions. The two C++ arguments are the first odd modulus and the exclusive upper limit. Use a compiler with 128-bit integer support. The last command processes 4,999,999,998 odd moduli. Only 5 was unresolved by the test. The largest multiplier needed was 157, first at 5,961,365,445. Progress goes to standard error.

The two bits of the reported mask mean the zero pattern and, at a prime power, the Legendre pattern, respectively. A single discrepancy excludes the corresponding possibility. The search stops as soon as both are excluded or the trial limit is reached. A surviving possibility is reported even if the trial limit was the only reason. A survivor is not evidence of a counterexample.

The project used Astra 6.3 extensively, with additional ChatGPT and Codex work on these arguments and checks. Independent review of the reciprocity argument is needed.
