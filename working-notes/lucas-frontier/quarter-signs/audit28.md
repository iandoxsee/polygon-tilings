# How one possible failure restricts all nearby coefficients

[Exact layers and returns](Audit28.lean) · [Coefficient restrictions](Lift28.lean) · [Earlier one-square criterion](audit27.md)

Fix an admissible Lucas pair $(P,Q)$ and $n>12$. A primitive prime here first divides the sequence at $n$ and misses the discriminant. A failure means no such prime has odd multiplicity. Write
$$
 O_n=\operatorname{lcm}_{q\mid n,\ q\ \mathrm{prime}}|U_{n/q}|,\quad
 L_n=|U_n|/O_n,\quad T_n=L_n/\gcd(n,L_n).
$$
The earlier test identifies failure with $T_n$ being a square. Its prime divisors are exactly the primitive primes with their full multiplicities, as recorded in `prime_profile` together with the existing `to_layer` and `avoid` lemmas.

## Spacing theorem

Suppose $(P,Q)$ fails. Take **any** finite set of its primitive primes at index $n$ and write $M$ for their product. For a second admissible pair $(R,S)$ put
$$
 D=P^2S-R^2Q.
$$
If $M\mid D$ and $M^2\nmid D$, **the second pair has a primitive prime of multiplicity exactly one at the same index**. In particular this holds whenever $M\mid D$ and $0<|D|<M^2$. These are `square_spacing` and `spacing_witness` in [Lift28](Lift28.lean). Both allow repeated factors in $n$ and either sign of either discriminant.

The normalized coefficient $Q/P^2$ is defined modulo $M^2$, since a primitive prime misses $U_2=P$. The congruence $M\mid D$ also ensures $R$ is a unit modulo $M$ by coprimality of the second pair. Of the $M$ lifts of a failed normalized class modulo $M$ to classes modulo $M^2$, **at most one can contain a failure**. For $R=P$ this says that a second failed coefficient $S\equiv Q\pmod M$ must in fact satisfy $S\equiv Q\pmod{M^2}$. These counts concern a class already known to contain a failure. They give no density estimate across arbitrary classes or indices.

### Why it holds

For a primitive $p$ put $e=v_p(U_n(P,Q))$. At a failure, $e$ is even and at least two. If $p\mid D$, the rank transfers to the second pair and, for every $1\le k\le e$,
$$
 p^k\mid U_n(R,S) \quad\Longleftrightarrow\quad p^k\mid D.
$$
In particular every **odd** $v_p(D)<e$ gives a witness at exactly that valuation, by `odd_shell`. The first power gives the spacing theorem by coprimality of the distinct prime squares.

To compare pairs, use homogeneity to put both first coefficients equal to $PR$. Their second coefficients are now $QR^2,SP^2$, differing by $D$. This scaling preserves divisibility at $p$. For a single pair $(A,B)$ and $x$ arbitrary, recurrence induction gives an integer $E$ satisfying
$$
 (A^2-4B)\big(U_n(A,B+x)-U_n(A,B)\big)
 = x\big(nA U_{n-1}(A,B)-2(n-1)U_n(A,B)+xE\big).
$$
This is an exact identity. With $x=D$, the parenthesis on the right is a unit at $p$, since the primitive rank gives $p\nmid nAU_{n-1}(A,B)$ and $p\mid U_n(A,B)$. Thus two hits to depth $k$ force $p^k\mid D$. The converse follows from recurrence congruence, which also transfers first rank.

## Exact cyclotomic identification

For characteristic roots $a,b$ and every $n>1$, [Audit28](Audit28.lean) proves
$$
 L_n=\left|\prod_{\zeta\ \mathrm{primitive}\ n\mathrm{th}} (a-b\zeta)\right|.
$$
The proof applies more generally to **any** natural number factorization $|U_j|=\prod_{1<d\mid j} f_d$ valid for every $j\ge1$. Let $C$ be the product over $1<d<n$ dividing $n$. Then $O_n\le C$ by [OldBound](OldBound.lean). To prove $C\mid O_n$, take a prime power $p^k\mid C$. If $p\nmid L_n$, cancel $L_n$ in $|U_n|=L_n O_n$. Otherwise a hit of $p$ in $U_{n/q}$ for any prime $q\mid n$ forces $q=p$, since for $q\ne p$ first-order lifting gives unchanged valuation at $p$, contradicting $p\mid L_n$. Every proper layer $f_d$ occurs in some $U_{n/q}$. Hence all $p$-divisible factors of $C$ occur together in $U_{n/p}$ and their full product divides $O_n$. This proves `exact_old` and `exact_last`. The integral cyclotomic factors already constructed in OldBound give `exact_piece`.

## A second way to check the multiplicities

For every positive $d\mid T_n$ the prime rank laws give $d\equiv\pm1\pmod n$ by multiplication. Put
$$
 W_d=|U_d^2-Q^{d-1}|=|U_{d-1}U_{d+1}|.
$$
Then $T_n\mid W_d$, and **for every prime $p\mid d$, $v_p(W_d)=v_p(T_n)$**. Indeed only one of $d-1,d+1$ is a multiple of $n$. When $p\mid d$, that neighbor is prime to $p$, so lifting from $n$ preserves the valuation. This proves `defect_dvd` and `defect_exact`. Taking $d=p$ gives `defect_iff`. A failure forces every primitive $p$ to have even valuation in its own $W_p$, and the converse holds too. Taking $d=\sqrt{T_n}$ at a failure gives $W_d=d^2u$ with $\gcd(u,d)=1$.

These are uniform necessary conditions. No contradiction follows for a single isolated square. In particular $T_n=1$ would supply no primes for spacing. Even when $T_n>1$, the surviving lift class contains the original pair. None of these statements assumes that such a pair exists above 30.
