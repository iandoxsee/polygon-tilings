# A criterion for repeated prime powers and a condition on the prime

[Prime-power calculation](linear-three.md) · [Joint parity test](joint-bound.md) · [Checks](check_orbits.py)

**Research draft.** Suppose the odd part of $b$ is $N=q^a$ with $q$ an odd prime, $a\ge2$. Keep $D>1$ and $c_*$ as in [the linear bound](linear.md). The original test forces
$$
                  b\le c_*(D+1)
$$
whenever $q\equiv3\bmod4$ and $(q-1)/2$ is an odd prime power or 1. This includes $3,7,11,19,23,47,59,83,107,163$. The criterion places no bound on the primes to be tested. We do not assume infinitely many primes of these forms exist. The separate result for $5$ continues to apply.

## 1. An algebraic criterion, valid at every odd prime

Take $H=EN$ and $u,J,w$ as in [the calculation at three and five](linear-three.md). The entire first section there works at any odd prime $q$. The sum over primitive roots retains $q-1$ out of $q$ entries, so their equality forces invariance under adding $H/q$ on all units. In particular $w=Ju$ satisfies
$$
                 \prod_{p\mid D,\ p\ {\rm prime}}(1+T_p)w=0
$$
on $G=(\mathbb Z/H)^\times/\{\pm1\}$. Here $T_p$ acts by multiplication of the argument by $p$. Write $G=O\times T$ with $O$ of odd order and $T$ of 2-power order. The group $O$ is cyclic since the odd component of the units modulo $q^a$ is cyclic.

**Criterion.** Suppose $\sum_{t\in T}T_tw$ has a nonzero component at some faithful character of $O$ over the algebraic closure of the binary field. Then $D$ has a divisor $d>1$ congruent to $\pm1\bmod H$.

Indeed, take that character component in the regular representation. The resulting vector is an element of the group algebra of $T$ with nonzero augmentation, since multiplication by the sum over $T$ is nonzero. Thus it is a unit, as seen by raising to a sufficiently large power of two. Every factor $1+T_p$ with nonidentity odd component is likewise a unit by faithfulness. The product of the remaining factors must vanish. In its expansion the empty subset at the identity must cancel. A nonempty subset therefore gives the required divisor. This yields the bound even at $E=1$, since the odd divisor then agrees with the same sign modulo $2N$. This argument only uses one character. It imposes no primitive-root condition on 2.

## 2. Verifying the criterion

Now put $m=(q-1)/2$ odd. The case $m=1$ is in the earlier proof. For $m=l^j$ with $l$ odd prime and $j\ge1$, the odd group has order $q^{a-1}m$. The operator $J$ already kills every character trivial on the subgroup of order $q$. A character remaining is faithful precisely when it is nontrivial on the subgroup of order $l$. Thus it suffices to prove that $Jh$ changes under a generator $z$ of that latter subgroup, where $h$ is the sum over the dyadic component before applying $J$. Indeed $T$ here is just the dyadic component using representatives in the odd-order subgroup modulo $q^a$. Lifts of $z$ may be chosen with dyadic component one. The calculation of $h$ in [§2](linear-three.md) works verbatim for this $q$. For $0<y<N$,
$$
 \begin{array}{ll}
 h(y+2)=1+h(y)&(E\ge2,\ y+2<N),\\
 h(y)=[y\text{ even}]&(E=1).
 \end{array}
$$
On any orbit of the order-$q$ subgroup, list the arguments as $y+iN/q$, $0\le i<q$, with $0<y<N/q$ a unit. Multiplication by $z$ maps these to another orbit by an affine permutation of the positions with slope $z\bmod q$, different from $\pm1$ since $z$ has order $l$ prime to $q$. If $Jh$ were invariant, the two lists of $h$ after this permutation would agree up to a constant, as $J$ adds the sum on each orbit.

For $E=1$ the lists alternate. For $E\ge2$ the lists have period four up to truncation, with each bit complemented two steps later, since $N/q$ is odd. For a list let $d(s)$ count the positions differing from their cyclic translate by $s$. This ignores complements and translations. At even $s$ with $0<s<q$, the alternating list gives $d(s)=s$. In the period-four case the $q-s$ nonwrapping comparisons all differ when $s\equiv2\bmod4$ and all agree otherwise. The $s$ wrapping comparisons have odd displacement and alternate, contributing exactly $s/2$. Thus
$$
 d(s)=
 \begin{cases}
   s/2 & 4\mid s,\\
   q-s/2 & s\equiv2\bmod4.
 \end{cases}
$$
Each pair of opposite nonzero shifts has exactly one even representative. The displayed values distinguish all these pairs, since the two ranges are disjoint. Hence an affine permutation matching lists up to a constant must have slope $\pm1$, a contradiction.

The proof uses the arithmetic reductions of the joint bound only in applying this parity result to a Lucas or Lehmer sequence. For other odd primes the faithful-character criterion can still be checked at a particular level. It has not been established in full generality.
