# An isolated prime for the multiplier 5

**Update.** [The new Lucas argument](q5.md) bypasses this rank criterion using a second sign calculation at even conductors. [The affine argument](affine5.md) now covers the common test alone as well.

For odd $m>3$ coprime to 5, the conjecture is that $\delta_2\delta_5 T_m$ never vanishes identically. Here is a sufficient criterion, with no upper bound on the number of index primes. This proof draft uses the projective identities and modular nonvanishing of [the two-difference note](q3.md). It does not require the general distribution formula. This local argument alone does not settle the full conjecture.

## 1. Two criteria

Use the radical of $m$ in what follows, keeping the name $m$. A sufficient test at the radical lifts to all positive exponents by the folding in §5 of the linked note. Choose any $p\ge7$ dividing $m$, and let
$$
 E=\operatorname{lcm}_{q\mid m,\ q\ne p}\operatorname{ord}_q(4),
 \quad H=\langle 4^E\rangle\subset\mathbb F_p^\times,\qquad
 h=(p-1)/|H|,
$$
where $E=1$ for an empty list and the lcm ranges over primes. The following is sufficient:
$$
 p-5>(h^4-1)(4\sqrt p+5).                                     \tag{1}
$$

A more flexible criterion uses four blocks of $h$ columns indexed by cosets of $H$. For $b$ outside $0,1,2,-1/2,1/3,\infty$ in the projective line, form the binary row with one 1 per block at the cosets of
$$
 2-b,\quad 2+1/b,\quad 2(b-2)/(b-1),\quad 3-1/b.                 \tag{2}
$$
It suffices that the span contain every pair of labels in the **second** block with zeros elsewhere. In particular rank $4h-3$ suffices, since the four block parities are equal in every row and these three constraints are independent.

To see that (1) implies this criterion, prescribe the four cosets independently and expand their indicators using powers of a multiplicative character of order $h$. The trivial term before dividing by $h^4$ is $p-5$. For each other term replace the exponents of the linear factors modulo $h$ by nonnegative representatives, obtaining a polynomial with at most five distinct roots. It is not an $h$th power up to scalar. The zeros at $-1/2,1/3$ force the exponents of the second and fourth factors to vanish for such a power, the pole at 1 then forces the third, and the zero at 2 forces the first. By the standard Weil bound for multiplicative character sums the absolute value is at most $4\sqrt p+5$, allowing for deletion of the five finite points. Thus all tuples occur under (1), and differencing two such rows proves the criterion.

## 2. The four arguments

Under a hypothetical miss put $K=5m$, $F(x,z)=j_K(c,e)$ with $x$ the projective coordinates at $m$ and $z$ that at 5. Put $f(x)=F(x,0)$, $d(x)=f(x)+f(2x)$, $A(x)=F(x,1)$. By the same projection as in §3 of [q3.md](q3.md),
$$
 T_{5m}(10b,u)=T_m(2b,u)+T_m(10b,u).
$$
Indeed the interval after allowing multiples of 5 starts at $5m/4$ and ends at $5m/2$. Removing the full period leaves the usual quarter, and the multiples of 5 give the other summand. Hence $d(x)$ depends only on the slots that are zero or infinity. This includes infinity by the boundary argument of [audit-q3.md](audit-q3.md). Thus $f(4x)=f(x)$.

The four-term relation at $z=-1$ and global negation give
$$
 A(x)=d(1-x)+f(2-2/x).
$$
Swap gives $F(x,2)=A(2/x)$ and $F(x,\infty)=f(2/x)$. The four-term relation at $z=1$ now reads
$$
 A(2/x)+A(-2x)+A(x-1)+A(2x/(1-x))=0.                           \tag{3}
$$
All ratios denote projective maps even at poles.

Write $x=(b,z')$ with $b$ the $p$-coordinate and all other coordinates $z'$ fixed. For generic $b$ as in (2), every $d$ term obtained by expanding (3) has a finite nonzero $p$-coordinate, so their sum is independent of $b$. The four $f$ terms have exactly the arguments in (2) at $p$. At the other primes each term uses a fixed projective transformation of $z'$. Since $f(4x)=f(x)$, the action of $4^E$ makes each $f$ term depend on the local coset only. The dot product of the four lists of values with each row is therefore constant. Every representation of a pair in the second block uses an even number of rows, by the first-block parity. Hence every pair of second-block values agrees. Since $2+1/z'$ permutes the product of the remaining projective lines, this says
$$
 f(b,z')=U(z')\qquad (b\ne0,\infty).
$$

## 3. Eliminating the boundary

Define
$$
 a(z)=f(0,z)+U(z),\qquad C(z)=a(z)+a(2z).
$$
Thus $C$ is the change in $d$ when the local coordinate goes from a unit to zero. It depends only on the zero or infinity slots of $z$. Also $a(-z)=a(z)$ by global negation.

Compare (3) at $b=-1/2$ and a generic value. The only changes are in $A(-2x)$, where $1+2x$ and $2+1/x$ now have zero $p$-coordinate. Hence
$$
 a(2+1/z)=C(1+2z),\qquad a(y)=C(y/(y-2)).
$$
In particular $C(y)=C(y/(y-2))+C(y/(y-1))$.

If no remaining slot is at 3, prescribe any subset of slots by taking $y=0$ there and $-1$ elsewhere. All three arguments have the same support of zeros and infinities, so $C=0$. This includes the empty product. If 3 is present, use the same assignment away from 3, and put $y=\infty$ at 3. Both right-hand arguments then have value 1 there, giving zero for every support containing 3. Finally take $y=2$ at 3, keeping the other entries. The equality $a(y)=a(-y)$ compares $C(y/(y-2))$ and $C(y/(y+2))$, which differ in support only by the slot at 3. Thus $C=0$ again and consequently $a=0$.

For the other boundary, the factor move at 5 gives $F(x,\infty)=f(5x)$, while swap gives $f(2/x)$. Thus $f(x)=f(10/x)$, identifying infinity with zero up to transformations on other slots. So $f$ is independent of the entire $p$-coordinate. The formulas in §2 now give this independence on every slice of $F$. This contradicts *Mixed digits* nonvanishing exactly as in [q3.md](q3.md).

## 4. Reach

[check_five.py](check_five.py) implements the rank criterion. For prime levels $7\le p\le10000$ it certifies 1,223 of 1,226, missing only $7,13,17$, which pass the direct floor test. For two-prime supports through 500, allowing 3 and excluding 5, it certifies 4,164 of 4,278 using either prime. These are counts of a sufficient condition, not failures of the conjecture. The main loss occurs when the other primes make $4^E$ have small order at every candidate prime.

