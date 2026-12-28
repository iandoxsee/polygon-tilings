---
title: "Primitive divisors of odd multiplicity at Lucas indices of the form $2^a q^b$ for $q=11,13$"
subtitle: "Quartic method in degrees five and six · Addendum for review"
author: "Ian Doxsee"
geometry: margin=0.9in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. Statement and idea

Let $P>0$ and $C\ne0$ be coprime integers with $D=P^2+4C>0$. Let $U_0=0,U_1=1$, $U_{n+2}=P U_{n+1}+C U_n$. Thus $Q=-C$ in standard notation.

**Proposed theorem.** Let $q$ be 11 or 13. For all $a\ge0$ and $b\ge1$, the term $U_{2^a q^b}$ has a prime divisor of odd multiplicity dividing neither $D$ nor any earlier positive-index term. There are no exceptions.

This includes $11,22,44,88,121,242$ and arbitrarily large exponents. We give the additional calculations for the method of the companion paper *Primitive divisors of odd multiplicity at Lucas indices of totient eight and their multiples* (A). We use the index reduction in A §2, the two-descent in A §4 and the local uniqueness lemma in A §5. No other project results are used.

**Idea.** At 11 and 22 there are five conjugate factors. In the real field of degree five every totally positive unit is a square. The only possible odd valuation inside the field is at its unique prime above 11, and multiplying by the rational number 11 corrects it. Then any three of five square conditions give an elliptic curve. We choose the three to keep the rank low.

# 2. The four possibilities

First take $q=11$. By A §2 we need only treat $L=11,22$, the two indices of totient ten. The relevant cyclotomic factor $A_L$ has full primitive valuation away from 11. In particular 2 cannot divide $A_{22}$ since the residual order would have to be 11. Thus a failure forces even valuations at every prime other than 11.

Put $\zeta=\exp(2\pi i/11)$, $u=\zeta+\zeta^{-1}$, $K=\mathbb Q(u)$ and $x=C/P^2$. For $1\le i\le5$ put
$$
 \theta_i=(2+\delta(\zeta^i+\zeta^{-i}))^{-1},
 \qquad \delta=1\ (L=11),\qquad\delta=-1\ (L=22).
$$
Pairing the roots of unity gives
$$
 A_L=e_L\prod_{i=1}^5(C+P^2\theta_i),\qquad e_{11}=1,\quad e_{22}=11 .
$$
Indeed the products of the five denominators are $\Phi_{11}(-1)=1$ and $\Phi_{11}(1)=11$. All factors are totally positive since $x>-1/4$ and every $\theta_i>1/4$. Away from 11 the denominators are units and the $\theta_i$ remain distinct, since $\zeta$ keeps order 11. A prime dividing $P$ cannot divide a factor there. Consequently the five factors have disjoint prime support away from 11 and all their valuations there are even.

The polynomial of $u$ is $u^5+u^4-4u^3-3u^2+3u+1$. The field has discriminant $11^4$, power basis, class number one and unit signature dimension five. The script certifies these facts. The unique prime over 11 has ramification index five, hence all five conjugate factors have the same valuation there and multiplication by 11 changes its parity. This argument applies also to a negative valuation. Choose $T=1$ or $11$ accordingly. Each $T(C+P^2\theta_i)$ generates a square fractional ideal. Removing the square of a generator leaves a totally positive unit, a square by the signature calculation. Thus
$$
 T(x+\theta_i)\in K^{\times2}\quad(1\le i\le5).
$$

# 3. Descent and local verification

Write $a_0=\theta_1$, $b_0=\theta_2$, $d_0=\theta_k$. Set
$$
 X=T(x+a_0),\qquad
 Y^2=X(X-T(a_0-b_0))(X-T(a_0-d_0)).
$$
Both finite places needed for descent are unique, over 11 and 2. With $-1$, four fundamental units and two prime generators, each of the two coordinates contributes seven candidate bits. Real signs leave dimension nine and the test at 11 leaves seven. The last test and subtraction of two for the two-torsion give the following bounds.

| $L$ | $T$ | $k$ | dimension after 2 | rank bound | possible $x$ |
|---:|---:|---:|---:|---:|---|
| 11 | 1 | 3 | 4 | 2 | $0$ |
| 11 | 11 | 3 | 3 | 1 | $-1/4$ |
| 22 | 1 | 4 | 3 | 1 | none |
| 22 | 11 | 3 | 3 | 1 | $0,-1/4$ |

For the last column we give two separate auxiliary primes. Either suffices. Both are inert by their orders modulo 11 up to sign. In the table the pairs are the multiplication factor $M$ of A §5 and the number of disks before the first-order test. The last count includes both choices of sign and is the same at both primes.

| $L$ | $T$ | $p=5$ | $p=7$ | surviving disks |
|---:|---:|---:|---:|---:|
| 11 | 1 | 3088, 6 | 16740, 10 | 2 |
| 11 | 11 | 3088, 6 | 16740, 10 | 2 |
| 22 | 1 | 3104, 6 | 16960, 8 | 0 |
| 22 | 11 | 3024, 6 | 16972, 8 | 4 |

The file `eleven.py` gives every known point in the power basis $1,u,u^2,u^3,u^4$. For the first row, in addition to the point at zero, one uses
$$
 (u^4-u^2-1,\ -2u^4-u^3+5u^2+u-4).
$$
For the third row a direction is obtained at
$$
 (b_0,\ (-9u^4+6u^3+15u^2-9u-1)/11).
$$
The other rows need just the point at the first listed coordinate.

As an example, in the first row the two directions modulo 5 are $(2,2,3,0,3)$ and $(2,0,0,2,4)$. They are independent. Their span excludes every nonzero pole direction. Of the six finite disks just the two at zero pass the next digit. In each the rational displacement direction lies outside this span. By A §5 this proves uniqueness, regardless of how many initial digits two putative points might share. The same tests give the displayed columns for all four curves. The calculations use all five square conditions when screening residues.

All remaining coordinates are impossible since $C\ne0$ and $D>0$. This completes the first family. These results apply to the stated real-root parameters. The proof gives no classification for complex roots.

# 4. The sextic field for 13 and 26

Here are the precise changes for $2^a13^b$. Use $L=13,26$ with $\zeta$ of order 13, $1\le i\le 6$ and the two signs of §2 in the same order. Now $e_{13}=1$, $e_{26}=13$. Away from 13 the argument is unchanged. The polynomial of $u$ becomes
$$
 u^6+u^5-5u^4-4u^3+6u^2+3u-1 .
$$
The discriminant is $13^5$, the power basis is integral, the class number is one and the unit signature dimension is six. There is one essential change. The rational number 13 has **even** valuation at the unique prime above it. Instead use the totally positive generator $\pi=2-u$ of norm 13. Take $T=1$ or $\pi$ according to the parity of the common valuation. As before each $T(C+P^2\theta_i)$ is a square in $K$, since every totally positive unit is a square. This applies simultaneously to all six factors even though $T$ need not be rational.

Use the same curve as in §3. The prime 2 is inert and only it and 13 are needed in the descent. In the last row the differences after multiplication by $T$ are units, so 13 is omitted. Every final dimension is three, giving rank at most one. Here are the dimensions before the two-torsion subtraction.

| $L$ | $T$ | $k$ | initial | real | at 13 | at 2 |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 1 | 3 | 16 | 10 | 8 | 3 |
| 13 | $\pi$ | 4 | 16 | 10 | 8 | 3 |
| 26 | 1 | 3 | 16 | 10 | 8 | 3 |
| 26 | $\pi$ | 3 | 14 | 8 | omitted | 3 |

Take $p=7$, inert since its order modulo 13 up to sign is six. The table lists the disks before and after the first-order test. As in A §5 check the pole condition $Tv^2\in\mathbb F_7$ directly for all nonzero directions in the span. No pole survives.

| $L$ | $T$ | $M$ | before | after | coordinates |
|---:|---:|---:|---:|---:|---|
| 13 | 1 | 117296 | 8 | 2 | $0$ |
| 13 | $\pi$ | 117000 | 6 | 2 | $-1/4$ |
| 26 | 1 | 117752 | 4 | 0 | none |
| 26 | $\pi$ | 117548 | 10 | 4 | $0,-1/4$ |

Use the point at the first listed coordinate to give the logarithm direction, except in the third row where we use
$$
 X=u^5-3u^3+2u^2+u,\qquad
 Y=(-34u^5+2u^4+109u^3-62u^2-29u+9)/13.
$$
In every surviving disk the differential direction is outside the span. Thus the list is complete by A §5. Again $x=0,-1/4$ are impossible. This proves the second family. We have used two of the six starting indices with totient twelve. This argument makes no assertion for 21 or 42.

# Review

Run `descent.gp`, `eleven.py`, `thirteen.py` and `replay.py` as described in the companion readme. The last program uses a second multiplication algorithm with shared curve data. Review A §§4–5 for the underlying mathematics and its sources, especially N. Bruin, *Chabauty methods using elliptic curves*, J. reine angew. Math. **562** (2003), 27–49. For the question see A. Granville, *Primitive prime factors in second-order linear recurrence sequences*, [§7](https://arxiv.org/abs/1212.6306).

The project used Astra 6.3 extensively. ChatGPT and Codex assisted with this extension, its computation, internal checks and exposition. This is a draft for independent review, with no priority claim.
