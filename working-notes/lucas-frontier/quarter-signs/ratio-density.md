# How many quartets can lose both terminal coordinates?

**Research note.** This is a counting argument for the infinity center of the prime-conductor [sign graph](sign-graph.md), using the [two terminal coordinates](two-step.md). It is independent of the unit rank and of which sign tests succeed. Applying it to a Lucas failure still needs the arithmetic hypotheses of the descent. The proof below is on paper.

## Uniform bound with a varying ratio

Let $p>30$ be prime, $D=\langle 2,-1\rangle$ in $\mathbb F_p^\times$, $r=[\mathbb F_p^\times:D]\ge2$, $2f=|D|$, and $d=(p-1)/2$. Choose any $\lambda\in D$ outside $\{\pm 1,\pm2,\pm 1/2\}$. In particular $\lambda=4$ always works. Among labels $c$ modulo sign, consider the quartets
$$
                      (1,2,c,\lambda c)
$$
with all labels distinct modulo sign. There are $d-4$ choices of $c$. Let $Z_\lambda$ count choices where both terminal coordinates vanish. Then
$$
 Z_\lambda\le 7(2f-1)/2,\qquad
 \frac{Z_\lambda}{d-4}\le \frac14+O(p^{-1/2})
$$
uniformly in $r,\lambda$. For fixed $r$ the constant $1/4$ can be replaced by $((3r-2)/r^3)^2$. The implied constant of the uniform estimate from this argument is large. For growing $r$ the elementary first bound gives a proportion at most $7/r+O(1/p)$.

Thus more than a quarter of this family passing all prerequisites, by any fixed positive margin and for sufficiently large $p$, forces a successful joint test. For growing $r$ even a fixed positive fraction suffices eventually. There is no independence assumption. The bounds can be averaged over any nonempty collection of allowed ratios because each has the same number of candidates. They count ordered choices, including repetitions of an unordered quartet when applicable.

## Why the bound holds

At infinity let $t_j$ be the vector of componentwise traces of $\eta_j=\zeta^j+\zeta^{-j}$ modulo two. For nonzero subscripts these are basis vectors indexed by the cosets of $D$. Indeed the real traces modulo sign are a basis before taking the componentwise trace, since a relation would give a multiple of the prime cyclotomic polynomial with zero constant term and degree at most $p-1$. Summing on doubling orbits gives the asserted basis in the Frobenius-fixed part.

Write $F(a,b)=t_{a+b}+t_{a-b}$, the trace of the product. Put $e=\lambda c$ and
$$
 X=F(1,c)+F(2,e),\qquad Y=F(2,c)+F(1,e),\qquad W=F(1,2)+F(c,e).
$$
By expansion the two terminal coordinates are $X+Y$ and $X+W$. Simultaneous vanishing means $X=Y=W$.

Since $\lambda\in D$, the eight colors entering $X,Y$ are those of $c+s$ for
$$
 s\in\{\pm1,\pm2,\pm1/\lambda,\pm2/\lambda\}.
$$
These shifts are distinct by the exclusions on $\lambda$ and $p$. Already $X+Y=0$ forces the color of $c+1$ to occur again. For each of the seven other shifts $s$, the map $c\mapsto(c+1)/(c+s)$ is injective away from its pole and avoids 1. At most $2f-1$ arguments map into $D$. A union bound and division by two for the representatives $c,-c$ prove the first bound.

For the other estimate fix the color of $c$. This fixes $W$, since $c\pm e=(1\pm\lambda)c$. If four colors were independently uniform, the most likely sum of their four basis vectors would be zero. Indeed splitting into two pairs with sum distribution $a$, the probability of any sum $w$ is $\sum_u a(u)a(u+w)\le\sum_u a(u)^2$. The zero probability is
$$
                 (r+6\binom r2)/r^4=(3r-2)/r^3.
$$
Hence among the $r^9$ color assignments to the nine linear forms (including $c$), at most a fraction $((3r-2)/r^3)^2$ satisfy both conditions.

To pass from assignments to actual residues, expand each prescribed coset indicator in powers of a character of order $r$ with kernel $D$, omitting the nine roots. A nonconstant term has at least one distinct root with multiplicity nonzero modulo $r$, so the polynomial is not an $r$th power. With $u$ active roots the multiplicative Weil bound gives $(u-1)\sqrt p$, with at most $9-u$ further deletions. Each assignment occurs $(p-9)/r^9+O(8\sqrt p+8)$ times. Summing gives the asserted fixed-$r$ estimate with error at most $r^9(8\sqrt p+8)/(p-9)$ in the proportion. For $2\le r\le 28$ the main term is at most $1/4$ and the error is uniformly $O(p^{-1/2})$. For $r\ge29$ use the elementary bound. This proves uniformity even when the ratio varies with $p$.

## What remains

A bound on *actual* arithmetic acceptance of the same family is needed. A direct next target is an upper bound on the number of $c$ for which some nonconstant pair of local torsion masks survives the real sign observations, under global division and alignment. Counting witnesses to failure may overcount a single bad quartet many times. For fixed $r$ there are only $2^{2r-2}-1$ nonzero mask pairs modulo constants, whereas for growing $r$ a naive union bound may be useless. The terminal-density calculation alone supplies no lower bound on sign rank. It also does not handle $r=1$, the four finite centers, composite supports or missing starting square classes. In particular these are not proportions of Lucas indices proved.

[Reproduction script](audit-ratio-density.py) · [Output](audit-ratio-density.txt)
