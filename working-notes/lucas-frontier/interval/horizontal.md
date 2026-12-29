# A logarithmic sign-deficiency bound for periods

**Proposed finite-level obstruction.** Let $m\ge5$ be odd. Use the notation $B,V_m,b$ of [the tower proof](vertical.md). Write $k$ for the codimension of the signs of the sine ratios $E_m(x,u)$ in $V_m$. At any prime $m$, an extra period requires
$$
 k\ \ge\ \tfrac12 \log_2 m-1.
$$
More precisely, at any odd modulus, including squarefree composites, **there is no extra period** if
$$
 2^{k+1}< \min\big(\sqrt m,\ \text{least prime factor of }m\big).
$$
If $k=0$, the conclusion holds regardless of the displayed bound. This proves the period conjecture at every power of [three](odd.md) and [five](five.md) since those sign proofs use conjugates of $\xi_m$, themselves sine ratios. Indeed $E_m(2,m+2)=\xi_m$.

## Proof

For a period $t$, the vector $v=(1+t)b$ lies in the orthogonal complement of the sine signs. This is a translation-invariant binary space of dimension $k$. Write $L$ for translation by 2. By Cayley–Hamilton the bits
$$
 v(j), v(2j), v(4j),\ldots
$$
satisfy a recurrence of order at most $k$ for any unit $j$. If the first $k$ vanish, the whole sequence vanishes. This also holds trivially for $k=0$.

Now $b(2^i j)$ is the XOR of digits $i+1$ and $i+2$ in the binary expansion of $\{j/m\}$, read from the point. The middle two quarters have initial digits 01 and 10. These fractions are not dyadic. Thus equality of every such bit for $j$ and $tj$ implies that the two expansions coincide or are complementary throughout. This gives $tj\equiv\pm j\bmod m$, as needed.

For $k>0$ put $H=2^{k+1}$. Among $0,t,\ldots,Ht$ modulo $m$, two consecutive points around the circle have gap at most $m/(H+1)$. Taking the positive index difference gives $1\le j\le H$ with $\|tj/m\|\le1/(H+1)$. Under the strict bound $j$ is a unit and $j/m<1/H$. Thus both distances are strictly less than $2^{-(k+1)}$. For the first $k$ doublings (including the initial position) both points stay outside the middle half, giving the required zero string.

## Computing the deficiency at a prime

For $m$ prime and $g$ an odd lift of a primitive root, the space of signs of $B$ is the span of all translates of the sign vector of $E_m(1,g)$ by the telescoping identity in [the binary note](binary.md). Thus $k$ is the degree of the gcd of its sign polynomial and $Z^{(m-1)/2}-1$. This is a sufficient obstruction even when the gcd is nonconstant. See [code](odd.py) and [log](odd.txt). Among 1,227 primes from 5 through 10,000, 1,059 have full rank and another 122 meet this sufficient bound. The 46 remaining levels are inconclusive by this criterion. There is no assertion here that the deficiencies obey a suitably small uniform upper bound.
