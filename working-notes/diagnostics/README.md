# Searches for counterexamples

[Context and definitions](../reader-guide.md) · [Proof calculations](../quartic/README.md)

These are bounded searches. None of the classification proofs relies on these counts. Use the plus-sign recurrence $U_{n+2}=P U_{n+1}+C U_n$ with $U_0=0,U_1=1$. All pairs are coprime. At a failure every primitive prime, if any, has even multiplicity. We exclude primes of the discriminant.

| Input range | Pairs | Findings |
|---|---:|---|
| $1\le P\le2048$, $1\le\lvert C\rvert\le2048$, $D>0$, $3\le n\le384$ | 5,027,190 | [Output](survey.txt). Above 18 only $(P,C,n)=(2,1,30)$. |
| $1\le P\le512$, $-65536\le C<0$, $D<0$, $3\le n\le256$, omitting the periodic pair $(1,-1)$ | 13,599,157 | [Output](negative.txt). Above 18 only $(1,-2,30)$ and $(1,-8,30)$. |
| $1\le P,H\le18000$, $C=H^2$, the nine starting indices in [the first paper](../nine/nine.pdf) | 196,974,291 | [Output](square.txt). Three failures in 1,772,768,619 tests. |

## Reproduce

Use C++17, 64-bit unsigned long and GMP with its C++ bindings. Standard error gives progress. For a quick check, try `./square 100` before the full runs.

~~~sh
g++ -O3 -std=c++17 survey.cpp -lgmpxx -lgmp -o survey
g++ -O3 -std=c++17 negative.cpp -lgmpxx -lgmp -o negative
g++ -O3 -std=c++17 square.cpp -lgmpxx -lgmp -o square
./survey 1 2048 2048 384 11
./negative 1 512 65536 256 19
./square 18000
~~~

The first two programs extract the cyclotomic factors recursively by exact division, remove all primes dividing the index and test the remaining absolute value for squareness. For $n>2$ the order argument in [§2](../quartic/paper.pdf) justifies this test. The final command-line argument limits **printing** below that index to two examples per class and index. Every failure is counted. Classes 0 through 3 give $C\bmod 4$ when $P$ is odd. Classes 4 and 5 denote $P$ congruent to 2 and 0 modulo 4 respectively. In a printed failure the last column is 1 if the failure persists on allowing a prime at its first appearance even if it divides the discriminant.

The square-coefficient program uses a different test. It repeatedly divides out common factors with the discriminant and terms of index $n/q$ for prime $q\mid n$. Every previously occurring prime dividing $U_n$ occurs in one of those terms by divisibility of the index by its rank of apparition. Output gives $P,H,n$ and the remaining primitive part.
