# A second check of all three ranks at 28

This argument replaces the rank and torsion computations in [the index-28 draft](twenty-eight.md). Use ordinary complete 2-descent for a monic irreducible cubic $g$ with root $r$. The Kummer map on $E:Y^2=g(x)$ injects $E(\mathbb Q)/2E(\mathbb Q)$ into $\mathbb Q(r)^\times/\mathbb Q(r)^{\times2}$ by $(x,Y)\mapsto x-r$, sending the identity to 1. This is the standard $x-\theta$ descent (see Schaefer, *2-descent on the Jacobians of hyperelliptic curves*, J. Number Theory 51, 1995).

For $\eta^3-\eta^2-2\eta+1=0$, all three roots needed are in $K=\mathbb Q(\eta)$. They are $\eta,-7/(\eta+2),-7\eta$ respectively for $E_1,E_2$ and the twist, by substitution. Each generates $K$. The three real conjugates of $\eta$ lie in $(-2,-1),(0,1),(1,2)$. The polynomial discriminant is $49$ and the field discriminant must also be $49$ since discriminant one is impossible by Minkowski. Thus the integer ring is $\mathbb Z[\eta]$. The Minkowski bound $6\sqrt{49}/27<2$ gives class number one. Two is inert by irreducibility modulo two. Seven is totally ramified by the Eisenstein polynomial for $\eta+2$.

For $x=u/v^2$ in lowest terms the integral element $u-rv^2$ has square norm. Outside 2 and 7 its valuations are even. Indeed these are the only primes dividing any of the three polynomial discriminants. For every other prime, $r$ generates the integer ring locally, and a prime ideal divisor fixes its reduction to the prescribed scalar $u/v^2$. Hence at most one place divides, of degree one. Above 2 and 7 there is only one place of odd residue degree, so its valuation must also be even.

Every image class is therefore represented by a unit. Unit signatures distinguish unit classes modulo squares. Indeed $K$ is cyclic by its square discriminant. The sign pattern of $\eta$ has a single negative, so its conjugates realize three independent signatures and the unit theorem gives dimension three. Ordering the three embeddings by increasing value of $r$, the possible signs of $x-r$ are $(+,+,+)$ or $(+,-,-)$ because the norm is positive. This gives rank at most one on all three curves by the Kummer injection and Mordell–Weil.

For $r=-7\eta$ the second pattern is precisely that of $\eta-1$, a unit of norm one. It would imply

$$ u+7v^2\eta=(\eta-1)w^2\qquad(w\in\mathbb Z[\eta]), $$

where integrality follows since the unit is invertible and the ring integrally closed. Only three parities need testing. In the field of eight elements squaring is a bijection. For $(u,v)=(1,0),(1,1),(0,1)$ modulo two, substitution forces $w$ to be $\eta,1,1+\eta$ modulo two respectively. Its square is then fixed modulo four. Reducing by the cubic, the right sides are $2\eta-1,\eta-1,2\eta^2+\eta-2$ modulo four. The coefficients of $\eta$ are $2,1,1$, contradicting the required $0,3,3$.

Thus the twist has rank zero. Finally, direct counts at 3 and 5 give orders $(5,9)$ for $E_1$, $(5,7)$ for $E_2$ and $(3,3)$ for the twist. Torsion injects at these good odd primes by torsion-freeness of the kernel of reduction over $\mathbb Q_p$. The first two curves have trivial torsion and their displayed finite points prove rank one. The last has exactly three torsion points since $(14,\pm49)$ lie on it.

This is a proof draft for independent review, with no Lean verification. Ian Doxsee used Astra 6.3 extensively in this research.
