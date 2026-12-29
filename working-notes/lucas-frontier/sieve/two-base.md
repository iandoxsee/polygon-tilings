# The remaining base two

Draft for independent review. Ian Doxsee used Astra 6.3 extensively. Keep the hypotheses and notation of [lifted-digits](lifted-digits.md) for the coefficients, and take $N=n=2^e\ge8$, $K=\lfloor N\theta/\pi\rfloor$. For complex roots the following are necessary at failure.

| Coefficients | Necessary condition |
|---|---|
| $4\mid Q$ | $K=0$ |
| $P$ even, $Q$ odd | $K=0$ or $N/2-1$, with the choice specified below |
| $P,Q$ odd, $Q\equiv1\pmod4$ | $|K-\lfloor N/3\rfloor|\le1$ |
| $P,Q$ odd, $Q\equiv3\pmod4$ | Impossible |

The case $Q\equiv2\pmod4$ is handled separately by [digits](digits.md) for $N\ge16$. Here doubling an index just moves one step up the same tower.

## Matching every sign

Let $F=\mathbb Q(\zeta_N+\zeta_N^{-1})$, $\xi=\zeta_N+\zeta_N^{-1}$ and $B=P^2-Q(2+\xi)$. The norm of $B$ is $V_{N/2}=\alpha^{N/2}+\beta^{N/2}$ by pairing opposite primitive powers. Every odd prime dividing this norm is prime to $Q$, and the reduced root ratio has order exactly $N$, since its $(N/2)$th power is $-1$. Hence it is primitive and away from the discriminant, with unchanged valuation in $U_N=U_{N/2}V_{N/2}$. As $B$ fixes the residue of the integral generator $\xi$ uniquely, there is just one place of $B$ above each such odd prime, of degree one. At failure all its valuations there are even.

Choose a reference $R$ supported only above two such that $B/R\equiv1\pmod4$ locally at two. For every unit the Hilbert symbols against $B/R$ are trivial at all finite places, by even valuations at odd places and the [unramified criterion](comparison.md#2-choose-a-reference-to-handle-two) at two. Thus by reciprocity the sign vector of $B/R$ is orthogonal to every unit signature. But the signatures already span the whole space. Indeed $E_3=1+\xi$ is a unit, and its negative signs among the odd positions below $N/2$ occur exactly between $N/3$ and $N/2$. There are $(N-4(-1)^e)/12$ of them, odd. The real Galois group is cyclic of order $N/4$, a power of two. In a generator, the binary polynomial of these signs has value one at 1, hence is invertible modulo $X^{N/4}-1=(X+1)^{N/4}$. Its translates therefore span every sign vector. Consequently $B$ and $R$ have **identical** signs.

## Choosing the reference

* For $4\mid Q$ use $R=1$.
* For $P,Q$ odd use $R=-1-\xi$ if $Q\equiv1\pmod4$ and $R=-1+\xi$ otherwise. These are units: a divisor prime would force the reduced root of unity to have order dividing six, impossible at odd places, and $\xi$ reduces to zero at two. The signs give a negative prefix through $\lfloor N/3\rfloor$ in the first case and a negative suffix above $N/6$ in the second. The latter is nonempty and omits position one, hence cannot equal a negative prefix. In the first case equal prefixes on odd positions permit at most one integer of disagreement between the endpoints.
* Suppose $P$ even. Both $2\pm\xi$ are totally positive and supported only at the unique prime over two, with $v_2(2\pm\xi)=4/N$ in the normalization $v_2(2)=1$. Indeed they are $(1\pm\zeta_N)(1\pm\zeta_N^{-1})$, and each factor has norm two in the full cyclotomic field, where two is totally ramified. If $4\mid P$ take $R=\epsilon(2+\xi)$, $\epsilon=\pm1$ chosen congruent to $-Q\pmod4$. Then $B/(2+\xi)=-Q+P^2/(2+\xi)$. If $P\equiv2\pmod4$ take $R=\epsilon(2-\xi)$ with $\epsilon\equiv Q\pmod4$. Here
$$
 B/(2-\xi)=Q+(P^2-4Q)/(2-\xi)
$$
and $8\mid P^2-4Q$. Both corrections vanish modulo four as required. This division is needed because $B$ itself is not a dyadic unit. The positive sign forces $K=0$ and the negative sign $K=N/2-1$.

The last assertion uses that $B$ is negative exactly at the odd positions through $K$ and both $1,N/2-1$ are odd. Thus the fixed-angle bounds of [lifted-digits](lifted-digits.md) apply here with $N>2/|\theta/\pi-1/3|$ in the third row. The [integer audit](audit_two_base.py) checked 24,577 sequence-index pairs, with 18 missing-witness examples, through $N=512$, $Q\le300$. It tests the odd part of the trace for squareness and obtains the cutoff from signs of successively doubled Lucas terms. These are checks of the arithmetic consequences only.
