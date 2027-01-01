# Exact test counts for actual index vectors

[Local words](local-words.md) · [Moving conductors](moving.md) · [Kummer realization](targeted.md) · [Checker](check_reachable.py)

**Research draft for review.** Fix $k\ge1$, $M=3^{k+1}$, $N=3^k$. Allow every prime coprime to $M$ and different from $\pm1\bmod M$. For the vectors of Local words at this conductor, the following are **exact minimum binary ranks** required to give a nonzero answer on every indicated index above 30, before handling the possible twist.

| Indices | Minimum |
|---|---:|
| $p,p^2,pq$ | $2$ |
| $p^e$, arbitrary $e\ge1$ | $\lceil\log_2(2k+1)\rceil$ |
| $p^e$ and $pq$ together | $\lceil\log_2(2k+1)\rceil$ |

Here $p,q$ are distinct allowed primes. The first line also works with $p^2,pq$ alone. By contrast the full formal vectors of [Moving §3](moving.md) need rank at least $2\cdot3^{k-1}$. This closes the optimization problem for these shapes. It leaves the supply of the rows for a given fixed sequence open.

## 1. Optimal colors

Identify the folded group of units with the additive group $G=\mathbb Z/N$, sending 2 to 1. A list of $t$ rows is the same as a coloring $f:G\to\mathbb F_2^t$, and adding a constant allows $f(0)=0$. For prime classes $a,b\ne0$, the answers at $p^e$ and $pq$ are respectively
$$
                   f(ea)+f((e-1)a),\qquad f(a)+f(b)+f(a+b).
$$
Every prescribed choice of classes is realized by arbitrarily large distinct primes by Dirichlet, even if $a=b$.

For $a\ne0$ record $i=v_3(a)<k$ and the digit $u=a/3^i\bmod3\in\{1,2\}$. For the first line assign the two digits the colors $10,11$ in either order, ignoring $i$. Multiplication by 2 switches them. For $pq$ with $a+b\ne0$ the first bit is 1. When $a+b=0$ the digits differ. One bit cannot suffice even for $p^2,pq$ alone, since $a=b$ in the second expression forces $f(2a)=1$ at every nonzero $a$, contradicting the first expression at $e=2$.

For all powers put $t=\lceil\log_2(2k+1)\rceil$. Choose a fixed nonzero color $c$. The colors outside $\{0,c\}$ come in $2^{t-1}-1\ge k$ pairs $x,x+c$. Give each valuation its own pair, one color per digit. Consecutive multiples $(e-1)a,ea$ have different labels. If one multiplier is divisible by 3 its value is zero or has higher valuation, and otherwise the two unit multipliers have different digits. This proves separation of all prime powers. For $pq$ at different valuations the color of the sum is that of the smaller valuation, leaving the other color. At equal valuations and equal digits the first two colors cancel and $a+b\ne0$. At equal valuations and different digits the first two sum to $c$, never used at $a+b$. Thus the very same $t$ bits work.

For necessity consider
$$
                 \{0\}\cup\{3^i,2\cdot3^i:0\le i<k\}.
$$
Any distinct $x,y$ in this set can be written as $(e-1)a,ea$: take $a=y-x$ and solve $(e-1)a=x$ modulo $N$. Indeed $\gcd(a,N)\mid x$ by the choices of digits. Hence all $2k+1$ colors there must be distinct. This proves both remaining minima, since any rank-$t$ system is equivalent for nonvanishing to $t$ independent rows.

## 2. Why these are legitimate local words

In fact **every binary word modulo constants** on this folded group can be prescribed by the Kummer method. Let $c_D(a)=[4\min(a\bmod D,-a\bmod D)>D]$ for powers $D$ of 3. Summing $c_{3D}$ over each fiber down to $D$ gives $c_D$ in bits. Indeed the three lifts of a unit representative have angles $x,x+2\pi/3,x+4\pi/3$ whose cosines have product $\cos(3x)/4$. The three lifts represent distinct folded labels.

At each $D=3^{j+1}$, $1\le j\le k$, the values of $c_D$ at $1,1+D/3$ differ, so the projection to this level has some primitive Fourier coefficient. All primitive frequencies at this level are conjugate under squaring by $\operatorname{ord}_{3^j}(2)=2\cdot3^{j-1}$, from lifting $4-1$. Consequently the original cosine word at $M$ is nonzero at **every nontrivial frequency**.

Now use the square-class map $v\mapsto B_v$ of [Targeted §1](targeted.md). A kernel vector would have constant cosine correlation there, hence zero projection at every nontrivial frequency by the preceding paragraph. On even vectors the trivial coefficient vanishes as well. Thus the map is injective on the even subspace. Any prescribed linear functional on that subspace extends to the span of the square classes, so the multiquadratic Galois argument realizes it. This realizes exactly the desired word modulo constants since constants are the annihilator of even vectors.

The finite batches in [Supply §§3–5](local-supply.md) give the following arithmetic consequence. For any fixed $k$ and integer $h\ge1$, for density one of eligible coefficient pairs, the indicated optimal $t$ tests and $h$ further copies of the first at distinct primes suffice for **witnesses at all the indicated indices** on a single set of primes of relative density
$$
                        (1-3^{-k})\left(1-\frac{2^t-1}{2^{t+h}}\right).
$$
Indeed apply [Local words §3](local-words.md), excluding the auxiliary primes and all primes with nonzero Legendre vector in the rank-$t$ output space with the copies appended. CRT gives the density. This handles either sign and the twist. Any fixed finite allowed list can be prescribed as squares at the tests. As in Supply this also works on either fixed nonzero coefficient line and its special family indexed by prime coefficients. The choice of the conductor and list precedes the limit in coefficient height. No supply for an individually prescribed sequence follows.

## 3. What changes at two arbitrary exponents

If $p^i q^j$ is required for every $i,j\ge1$, then rank at least $\lceil\log_2 N\rceil$ is necessary. Take $a=1$ and $b\ne0$. Varying $i$ with $j=1$ makes every $x$ possible in the expression
$$
                     f(x)+f(x+1)+f(x+b)+f(x+b+1).
$$
Thus $x\mapsto f(x)+f(x+1)$ must be injective. An upper bound is $2\lceil\log_2 N\rceil$: inject the $N$ labels into the field of order $2^{\lceil\log_2 N\rceil}$ and color a label of image $s$ by $(s,s^3)$. Sums of colors of two distinct labels determine the unordered pair, since the first coordinate determines the nonzero sum and the second then determines the product by the cubic identity. In the general four-term expression compare the two edges from $x$ to $x+a$ and from $x+b$ to $x+b+a$. These are distinct unordered pairs since $b\ne0$ and the group has odd order. This construction also separates all prime powers.

Run `python3 check_reachable.py` with assertions enabled. It checks both optimal colorings, the necessity set and the cosine translate rank through $N=729$.
