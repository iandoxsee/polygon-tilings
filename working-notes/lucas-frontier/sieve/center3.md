# One step from the middle at a factor of 3

For prime $s\ge5$, put $m=3s$. Consider the [three-level equations](pair_transport.md#1-the-equations) with cutoff $a=(m-3)/2$ or its reflection $(m+1)/2$. Both exceptional signs are impossible. For ordinary labels choose the simultaneous sign of $c$ so that $z=2c/3\bmod s$ lies between 1 and $(s-1)/2$. Then

* for $z<s/6$ we must have $z$ even,
* for $s/6<z<s/3$ we must have $z$ odd.

This rules out exactly $r+(r\bmod2)$ of the $(s-1)/2$ values of $z$ where $r=\lfloor s/6\rfloor$, asymptotically one third. This is the count removed by the single relation below. We make no claim that the others work.

## Why four rows cancel

Reflect the weights if necessary to take $a=3b$, $b=(s-1)/2$. Write $(1,k)$ for a multiplier congruent to $1\bmod3$ and $k\bmod s$. Put $f(t)=(t\bmod s)\bmod2$, $M(t)=[s<3(t\bmod s)<2s]$ and

$$
 B(k)=\sum_j X_j f(kj/3),\qquad S(k)=B(k)+B(2k).
$$

Here and below fractions in residues use modular inverses. The function $S$ is even since $f(2t)=[2(t\bmod s)>s]$ and negation complements both parities away from zero. At the middle shift we have
$f(t+b)=f(t)+f(2t)+f(b)$ by checking whether the addition wraps.

Let $U(k)=E_m(1,k)+E_m(1,-k)$ for $k\ne0$. In the first varying term of the floor bit the argument $(u-1)j+a$ is a multiple of 3. Divide by 3 to obtain $f((\pm k-1)j/3+b)$, giving $S(k-1)+S(k+1)$ in the sum. In the other varying term the two residues of $uj$ have the form $sx+3y$ and $sx+3(s-y)$ reduced modulo $3s$, with $x=j/s\bmod3$ and $y=kj/3\bmod s$. Their unreduced parities add to one. For $x=1$ exactly one wraps outside the middle third and neither inside. For $x=2$ exactly one wraps outside and both inside. Thus their reduced parities add to $M(y)=f(y)+f(3y)$. We get

$$
 U(k)=S(k-1)+S(k+1)+B(k)+B(3k).
$$

Substitution now gives

$$
 U(2)=B(1)+B(3)=U(1/2).
$$

In particular the four upper rows at $k=2,-2,1/2,-1/2$ add to zero at every position.

## Applying the identity to the inverse targets

For ordinary targets the [column formula](pair_transport.md#2-a-table-with-at-most-p-different-columns) gives $U(k)=1+M(z/k)$, since negation interchanges the first and last column classes and leaves the middle one fixed. Thus $M(2z)=M(z/2)$. With the chosen sign, $M(2z)$ detects $s/6<z<s/3$, while $M(z/2)$ detects odd $z<s/3$. This proves the stated restrictions. There are $\lceil r/2\rceil$ forbidden odd residues and $\lfloor s/6\rfloor-\lfloor r/2\rfloor$ forbidden even ones.

For either exceptional sign the same column formula at row label zero gives the target at $(1,k)$ as $M(2(k^{-1}-1)/3)$. At $k=2$ the two terms add to $M(1/3)+M(1)=M(1/3)$. At $k=1/2$ they add to $M(2/3)+M(2)=M(2/3)$ for $s\ge7$. Exactly one of $1/3,2/3\bmod s$ is in the middle third. Indeed the former is in it when $s\equiv2\bmod3$ and the latter when $s\equiv1\bmod3$. This contradicts the identity. At $s=5$, the four labels repeat in pairs, and a direct check of all three levels handles this case.

The [audit](center3.py) verifies the small case directly and tests the identity and its target restrictions through $s=1000$. The unbounded claim uses the argument above. Run from this directory with Python 3.10+.

~~~sh
python3 -B center3.py
~~~

[Scope and verification](dual.md). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and exposition. Draft for independent review.
