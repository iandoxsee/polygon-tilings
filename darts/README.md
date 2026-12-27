# A sharp numerator bound for three-triangle dart dissections

**Beyond this scheme.** [Two nested extensions](growth.md) give superexponential growth of the reduced numerator with the number of pieces.

Following [Deng and Praton, Theorems 2–4](https://arxiv.org/abs/2308.06423v1), let $D(a)$ have cyclic vertices $A=(0,1)$, $B=(1,1)$, $C=(1,0)$ and $D=(a,a)$, with $a>1$. Its area is $a-1$. Write $a=r/(2s)$ in lowest terms when the denominator is even. They give all odd counts at least $r$, and smaller odd counts under additional hypotheses. We vary their line through the reflex vertex $B$.

**Claim.** For each odd $N\ge5$, the largest reduced numerator attainable by this three-triangle scheme is $N^2-8$. In particular,

$$
D\left(\frac{N^2-8}{6N-16}\right)
$$

admits $N$ equal-area triangles. This is the minimum odd count for this dart **within the scheme**. Whether some other dissection attains a smaller odd count remains open here.

![Seven equal areas in the dart with parameter 41/26](seven.svg)

## Parametrizing the cut

Choose $1\le i,j\le (N-1)/2$, put $x=2i/N$ and $y=2j/N$, and set

$$
P=C+x(D-C),\qquad Q=A+y(D-A).
$$

The two wing triangles $BCP,BAQ$ have areas $x(a-1)/2,y(a-1)/2$. Conversely, to assign them $i,j$ out of $N$ equal parts, these parameters are forced. The determinant at $B$ vanishes exactly when

$$
(2a-1)xy-a(x+y)+1=0,\qquad
a=\frac{1-xy}{x+y-2xy}=\frac{N^2-4ij}{2N(i+j)-8ij}.
$$

The denominator is positive and $a>1$ since $(1-x)(1-y)>0$. Also $ax<1$ because the difference between $x+y-2xy$ and $x(1-xy)$ is $y(1-x)^2>0$. Likewise $ay<1$. Thus $P$ lies southeast and $Q$ northwest of $B$, placing $B$ strictly inside the segment $PQ$.

Indeed the dart is triangle $ACD$ with triangle $ACB$ removed up to shared edges. The chord $PQ$ cuts off triangle $PDQ$ and leaves a convex quadrilateral $ACPQ$ split at $B$ into the two wings and $ACB$. Hence the central triangle has the remaining $N-i-j$ parts. Subdivide each triangle by dividing a base equally and joining to the opposite vertex. This allows a vertex in the interior of another triangle's edge.

## Sharpness

The numerator before reduction is odd. If $ij=1$ the fraction reduces to $(N+2)/4$. Otherwise it is at most $N^2-8$. At $i=1,j=2$ equality survives reduction, since

$$
(N^2-8)-(6N-16)=(N-2)(N-4).
$$

Any prime dividing both numerator and denominator must divide $N-2$ or $N-4$, and hence 4 or 8 respectively, impossible for an odd numerator. For $N=3$ the only possibility is $5/4$. Comparing these maxima for smaller odd counts proves the minimality statement.

At $N=5,7,9,11$ the parameters are $17/14,41/26,73/38,113/50$. For $N\ge7$, $s=3N-8$ is odd and $r-3s=N^2-9N+16>0$. Every odd divisor of the even number $r-s$ is at most $(r-s)/2<r-2s$. Thus neither hypothesis of Deng–Praton Theorems 3 and 4 holds for this tail.

## Inverting the scheme

For fixed $a=r/(2s)$ and $N$ write $L=r-2s$, $T=r-s$, $p=N-2i$ and $q=N-2j$. The equation becomes $NL(p+q)=2Tpq$, or

$$
(2Tp-NL)(2Tq-NL)=N^2 L^2.
$$

Both factors must be positive, since $2Tp-NL=NLp/q$ and likewise for the other. Enumerate positive divisor pairs and retain precisely those for which the recovered $p,q$ are positive odd integers less than $N$. This tests existence for that count within the scheme.

The companion script enumerates every pair through $N=101$, checks the inverse calculation through 25, and constructs each of the individual equal-area triangles for the maximizing examples through 101 using exact rational arithmetic.
