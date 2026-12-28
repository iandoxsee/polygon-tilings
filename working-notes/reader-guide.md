# Why a new prime can still hide inside a square

**Why a tiling researcher might care.** [Try the weighted domino example](response/README.md). A prime appearing an odd number of times in one factor can separate two terms of the tiling formula that would otherwise be hard to distinguish. That tells us how long a recurrence we really need to compute a physical observable.

**Reader's guide · 28 December 2026.** These are working proofs for independent review. The project used Astra 6.3 extensively, including for the mathematics. ChatGPT and Codex assisted with the extensions, checks, writing and selected Lean proofs.

[One short argument](smooth/smooth.pdf) · [One explicit classification](quartic/paper.pdf) · [Calculations to replay](quartic/README.md) · [What Lean checks](lean/README.md) · [All notes](README.md)

**What counts as a witness?** The [Lucas statement audit](fibonacci/target-audit/README.md) works through an example where two new primes arrive together and only one has odd multiplicity. It explains how the same question can be tested without finding any prime factors of the term.

**A complete example.** [Sixteen ways to make a square](fibonacci/smooth.pdf) proves the Fibonacci product result on all indices built from 2, 3 and 5. The [formal proof](lean/FirstPrimes/FibSmooth.lean) includes the classification and the count.

**A step beyond that example.** [One high exponent](fibonacci/powers.pdf) explains why allowing bigger powers can make a question easier. [The unrestricted reduction](fibonacci/bridge.pdf) identifies what remains to check when many different primes occur together.

## What changes when the index can be anything?

Take $F_{10}=55=5\cdot11$. The 5 has appeared before, in $F_5$. The 11 is new. Multiplying 55 by any selection of earlier positive Fibonacci numbers leaves exactly one copy of 11, so the product cannot be a square.

Compare $F_6=8$. Its only prime, 2, already appeared in $F_3=2$. In fact $F_3F_6=16$. And $F_{12}=144$ is already a square.

The [unrestricted draft](fibonacci/unrestricted.pdf) proposes that these two exceptions explain the entire pattern above index 2. Each other index introduces some prime an odd number of times. One can then include or omit each of $F_1$, $F_2$, the pair $F_3,F_6$ together, and $F_{12}$. That gives $2^4=16$ choices, counting index sets even when the products have equal numerical values.

The hard part is proving the new prime exists even at indices with millions of different prime factors. The draft turns a hypothetical failure into a condition on a power series. Squaring modulo 2 erases every cross term, leaving only even powers. The proof identifies an odd power that would have to survive. The [review checklist](fibonacci/README.md) points to the steps that need scrutiny.

## A pencil-and-paper starting point

Take the Pell sequence. Start at 0 and 1. Double the last number and add the one before it. This gives 0, 1, 2, 5, 12, 29, 70, 169, …

At index 5 we get 29. It is prime and has never occurred before. Multiply 29 by any collection of earlier nonzero terms and the product still contains exactly one copy of 29. A square needs pairs of every prime, so such a product can never be a square.

At index 7 we get $169=13^2$. The prime 13 is new, yet both copies arrive together. At index 30 the same phenomenon is harder to spot.

![Each prime factor of the thirtieth Pell number with the index where it first appeared. Only the two copies of 31 are new.](pell30.svg)

The thirtieth term itself is **not** square. But it can participate in a square product. In fact

$$
U_2 U_3 U_5 U_6 U_{10} U_{15} U_{30}
= (2^2\cdot 5^3\cdot 7\cdot 29^2\cdot 41\cdot 269\cdot 31)^2
$$

Try checking both sides. Start with 269, which forces the inclusion of term 15 among the proper divisors of 30. Then do the same with 41 and 7. The remaining odd exponents tell you to include 2, 3 and 5.

Here is the general rule behind that exercise. If the largest index in a product of **distinct** terms has a new prime of odd exponent, the product cannot be square. An exponent of three works just as well as one. If this test fails, one must still deal with the old prime factors. The test alone does not give a square relation.

This is the arithmetic question that grew out of work on domino tilings. In recurrence problems, products of square roots can agree when their radicands multiply to a square. Detecting square relations helps distinguish the contributions to a recurrence. The results below concern the number theory. They do not by themselves give a new domino count or a shorter recurrence.

## What would matter to a specialist?

[Granville, §7](https://arxiv.org/abs/1212.6306) explicitly conjectures that **for each nonperiodic Lucas sequence, all sufficiently late terms have a primitive prime divisor of odd multiplicity**. He proves it for an important congruence class in Theorem 3. His discussion explains why the other cases are difficult. The classic [Bilu–Hanrot–Voutier theorem](https://doi.org/10.1515/crll.2001.080) guarantees a primitive divisor beyond 30. Pell index 30 illustrates the extra demand made by parity.

There are two independent ways of making progress. Fix the sequence and cover **all** indices, as in the proposed [Fibonacci classification](fibonacci/Fibonacci.pdf). Or impose conditions on the index and vary **all** the parameters in a stated class. The second approach gives the short arguments here. Neither quantifier order implies the other.

| What varies? | Proposed result | What is still missing? |
|---|---|---|
| All Lucas and Lehmer parameters, even with complex roots, and indices supported on a fixed finite set of primes | [Finitely many exceptions](smooth/README.md) beyond 12, 18 or 30, depending on the class. The boundaries are sharp. | The proof gives no list or computable bound on the exceptions. |
| All coprime Lucas parameters with distinct real roots, on five families | [An explicit classification](quartic/README.md) with the single exception Pell 30. The [addendum](quartic/eleven.pdf) covers powers of 11 or 13 multiplied by any power of 2, without exception. | The [new proof](quartic/paired.pdf) adds 21, 42 and their families, plus powers of 17 or 19 with arbitrary doublings. Arbitrary prime support remains open. |
| A square second coefficient in the plus-sign recurrence | [Nine families](nine/README.md) with precisely three exceptional triples, plus an extension after doubling | The application to the entire Pell conic retains the earlier sign hypotheses. |
| Two odd coefficients and positive discriminant | [A proposed unrestricted-index proof](fibonacci/unrestricted.pdf) and [tests of the sign calculation](fibonacci/target-audit/README.md) | The sign obstructions at the reduced levels are formalized. The derivation from a Lucas failure still needs work in Lean. |

These statements have different strengths. A divisor occurring **exactly once** would give more information about repeated prime factors and Wieferich phenomena. [Riasat, Theorem 1.1](https://arxiv.org/abs/2611.20650) studies abundance of such divisors assuming the rational $abc$ conjecture for a fixed sequence, including families with $\varphi(n)/n$ bounded below. None of the proofs here settles the exponent-one question. [Bremner and Tzanakis](https://doi.org/10.4064/aa126-3-4) study squares and almost squares of whole terms with restrictions on index support. Their [work on squares](https://doi.org/10.1016/j.jnt.2006.10.007) also uses elliptic Chabauty. Here arbitrary old factors of the term are allowed. Those comparisons establish a relevant question and a methodological precedent. They do not establish priority.

## Two proofs in ordinary language

**Finiteness.** An index like $2^{100}3^{50}$ looks unmanageable. Keep five copies of each prime and move the remaining powers into the two roots defining the sequence. For a fixed set of permitted primes, only finitely many smaller indices can now arise. The part of a term that can contain new primes becomes a product of linear expressions at one rational ratio. If all the new exponents are even, each expression is a square up to finitely many possible multipliers. With five such expressions we can build a curve of genus two. Faltings' theorem gives finitely many points. A separate argument recovers the original index and parameters. Without this last step the proof would only control the compressed ratios.

![Five forms come from three, four or five cyclotomic factors and the available square coordinates](smooth/five.svg)

**An explicit list.** Consider the recurrence $U_{n+2}=P U_{n+1}+C U_n$. Keep the ratio $x=C/P^2$ in lowest terms. It has a square denominator. That fact survives the factorization over a number field and greatly restricts which factors can be squares together. Three of the restrictions produce an elliptic curve. Its global rational points over that field have only a few independent directions locally. Asking that the original $x$ be rational gives another direction. When it lies outside the first set, two different rational values cannot lie in the same small neighborhood on the chosen branch. Checking the first two digits narrows down the neighborhoods. The **first digit where two answers differ**, however far out, proves uniqueness.

![How the five starting indices generate larger indices](quartic/families.svg)

**A useful corollary.** For coprime $P>0,C\ne0$ with $P^2+4C>0$, the proposed results give a primitive divisor of odd multiplicity at **every $N>12$ divisible by four whose prime factors are at most five**. Write $N=2^a3^b5^c$. With $b=c=0$ use 16. With $b=0<c$ use 20. With both $b,c$ positive use 30, whose one exception is not divisible by four. That leaves $c=0<b$. Use 24 if $a\ge3$. When $a=2$ we have $b\ge2$ and use [the calculation at 36](nine/doubled.pdf). This is the only case requiring that second paper.

## Language across the drafts

The earlier files mix standard and local vocabulary. The following convention should govern a consolidated paper.

| Term | Meaning and recommended usage |
|---|---|
| Lucas sequence of the first kind $U_n(P,Q)$ | Standard recurrence $U_{n+2}=P U_{n+1}-Q U_n$. The plus-sign drafts use $C=-Q$. The discriminant is $D=P^2-4Q$. |
| Rank of apparition of a prime | The first positive index where the prime divides a term, when it exists. The Mordell–Weil rank in the curve calculations concerns independent points on an elliptic curve. |
| New prime or first appearance | Absent from all earlier positive-index terms. For example 5 first occurs in Fibonacci term 5, and also divides the discriminant. |
| Primitive divisor | In the Lucas notes using the stricter convention, also exclude primes dividing the discriminant. The Lehmer exclusion is given in the finiteness note. Some sources use “primitive” differently. |
| Odd multiplicity or odd valuation | The exact exponent of the prime in the term is odd. “Simple” means exponent one. |
| Homogeneous cyclotomic factor $A_n=\Phi_n(\alpha,\beta)$ | Also called a Lucas atom in [the literature](https://arxiv.org/abs/2308.10216). A prime dividing the index can be old even in this factor. Do not call the entire factor the primitive part without accounting for those primes. |
| Witness, inherited prime, bit | Local shorthand. State the precise prime conditions, use “previously occurring prime”, and write the sign or residue in $\mathbb F_2$ where applicable. |
| Level, projective value, PS | These depend on the file. Name the modulus, give the relevant function or equivalence relation and cite the actual manuscript and section on first use. |

## A practical review plan

1. **Start with a single falsifiable statement.** The [finiteness proof](smooth/smooth.pdf) is the shortest route for a number theorist. Try to invalidate the recovery of $w$ when $|Q|=1$, or one of the three infinite boundary families.
2. **For a computational referee, choose 30.** Derive the polynomial from the recurrence. Check that $P=2,C=1$ gives $31^2$ and that the factor at 5 is harmless. Inspect the two twists in [the paper](quartic/paper.pdf). Recompute a rank bound with another implementation if possible. Use the differential argument to explain why the surviving disks contain no other answers.
3. **For the older drafts, split the review by expertise.** The [sign note](reciprocity/signs.pdf) isolates a short number-field calculation from the later modular arguments. The latter are the main obstacle to offering the long classifications to a general referee. Keep their dependencies visible, including the separate [audit and correction](lucas/audit/audit.md).
4. **Ask for a reconstruction.** A reader should be able to derive the direction test on paper, recover the example and name the assumptions left to check. A program reporting success is useful after those steps. The [Lean inventory](lean/README.md) gives precise hypotheses for selected lemmas. No formalization here proves an entire paper.

These are internal checks. External mathematical review and a search for earlier treatments of the individual curves are still needed.
