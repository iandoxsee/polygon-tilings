# Prior art on simple primitive primes of Lucas sequences

Search conducted 2 January 2027 UTC. [Query log](search39.tsv) · [Lean theorem](scale39.md) · [Separate proposed numerical improvement](spectral39.md)

## Assessment for publication

**Do not claim the first uniform solution of Granville's eventual odd-multiplicity question.** Eren Ercan's [Powerful Fibonacci, Lucas and Pell numbers, non-Wieferich primes and arithmetic counting](https://doi.org/10.5281/zenodo.25482904) gives a stronger statement in its registered abstract. [DataCite's version record](https://api.datacite.org/dois/10.5281/zenodo.25482904) was registered on 21 December 2026. It says, verbatim,

> For coprime Lucas and Lehmer pairs the product of simple primitive primes is at least \(A^{\varphi(n)/100}\) for \(n\ge2^{173}\), where \(A\) is the larger root modulus.

For the admissible integer Lucas pairs treated here, $A>1$. With the usual meaning of simple primitive prime this would imply our existence conclusion at a **53-digit** index and also bound the product. An odd prime follows because 2 cannot have rank greater than three in a coprime Lucas sequence. The [concept record](https://doi.org/10.5281/zenodo.25482903) and version are the same work. Semantic Scholar (Corpus ID 298581674) also indexes the claim. This is evidence of prior disclosure, irrespective of whether the proof ultimately stands. The DOI landing page and Zenodo API returned HTTP 403. DataCite exposed the abstract, OpenAIRE pointed back to Zenodo and I found no independent full-text copy. I have **not** checked that paper's definitions, full proof, exact assumptions or any associated formalization.

The earliest uniform draft located in this project's recent branch history was [07cc08c8f](https://github.com/iandoxsee/polygon-tilings/commit/07cc08c8f), dated 1 January 2027, followed by [the uniform Lean argument](https://github.com/iandoxsee/polygon-tilings/commit/24f87eee0) and [the explicit version](https://github.com/iandoxsee/polygon-tilings/commit/c86ee7135) the same day. These commit dates establish the order in the records checked. They do not date private discovery.

Two narrower contributions are worth distinguishing.

* **Formal proof.** I found no earlier public Lean development in the sources examined that states the same all-pairs, every-large-index, simple primitive divisor theorem with an explicit universal cutoff. Our reproducible contribution is the Lean proof, including a specialization of OpenAI's machinery, the transfer to varying cyclotomic fields, and the quantitative estimates. The claim should be phrased as a verified construction. A worldwide first in formalization has not been established.
* **Numerical improvement under review.** The [new spectral draft](spectral39.md) proposes $n\ge10^{16}$ and exponent $1/2000$ instead of Ercan's advertised $1/100$. This would lower the starting point by a factor of about $1.20\cdot10^{36}$ and give a weaker product bound on the common range. It needs an independent proof check and comparison against the full text. Neither the twelve-direction construction nor the use of spectral heights for simple primes should be claimed as new.

## What counts as the same result?

Write $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$ for coprime nonzero integers, with $D=P^2-4Q\ne0$ and no positive zero. A **simple primitive** prime is an odd $p\nmid QD$ first dividing at index $n$ with $p^2\nmid U_n$. A prime occurring three times meets the odd-multiplicity condition but fails simplicity. A simple prime that occurred earlier cannot certify the new-prime condition. For example, in $F_{12}=144$ no prime is simple, and in $F_{10}=55$ the simple prime 5 is old. One needs at least one witness at each index.

At good odd primes the rank is the multiplicative order of the root ratio in the residue field. It divides $p-(D/p)$, with $(D/p)$ the Legendre symbol. Lifting from the rank to this multiple leaves the valuation unchanged because the multiplier is prime to $p$. Thus the target requires a Lucas non-Wieferich prime of **each prescribed sufficiently large rank**. Counts of primes up to a given size or ranks of density one do not exclude infinitely many missing ranks.

## Closest results and boundaries

| Source and evidence | What it addresses | Distinction relevant here |
|---|---|---|
| Carmichael (1913), Schinzel (1974), [Bilu–Hanrot–Voutier (2001)](https://doi.org/10.1515/crll.2001.080). Checked via [zbMATH](https://zbmath.org/1653369) and Granville §1c | Ordinary primitive divisors. BHV gives every index above 30. | No control on multiplicity. The number 30 is sharp for ordinary existence over Lucas pairs. |
| [Kiss (1987)](https://zbmath.org/62395), [Kiss (1990)](https://zbmath.org/4156517). Reviews | Wieferich-type primes and primitive prime powers | Relate sizes of primitive factors to large exponents, under additional hypotheses. |
| [Granville (2012)](https://doi.org/10.4064/aa155-4-7), [full text](https://arxiv.org/pdf/1212.6306) §§1a–1c and 7 | Theorem 3 gives an odd valuation outside $1,2,3,6$ when $D>0$ and $Q\equiv2\bmod4$. His $b,c$ are $P,-Q$. §7 asks for a threshold depending on each sequence. | Theorem 2 uses first appearance. Theorem 3 excludes the discriminant. Granville explicitly discusses first power in §1a. Specify nondegeneracy since $D=0$ would introduce repeated roots. |
| [Ribenboim–Walsh (1999)](https://doi.org/10.1006/jnth.1998.2315), [Yabuta (2007)](https://doi.org/10.1080/00150517.2007.12428206). Review and Riasat §1 | Conditional on abc, powerful parts of binary recurrences with positive and negative discriminants | A non-powerful term has a simple prime, possibly old. |
| Ribenboim (2001), [Peng (2020)](https://doi.org/10.1016/j.jnt.2019.11.007), [Anitha–Mumtaj Fathima–Vijayalakshmi (2023)](https://arxiv.org/pdf/2101.04901) §§2–3 | Infinitude or lower counts for non-Wieferich primes under abc variants | The latter paper's Example 2.4 flags a gap in [Rout (2019)](https://doi.org/10.7169/facm/1709). The rational cyclotomic congruence $p\equiv1\bmod m$ does not generally transfer to a quadratic ratio. |
| [Kym (May 2026)](https://arxiv.org/pdf/2605.24909), abstract and introduction | Square classes in coprime Lucas products, $Q=\pm1$, positive discriminant | Fixed support and product restrictions, including a conditional finiteness argument. |
| [Riasat (November 2026)](https://arxiv.org/pdf/2611.20650), Theorem 1.1 and Corollary 1.2 | Assuming rational abc, simple primitive primes for density-one indices of each fixed sequence, both signs of $D$. Includes eventual results when $\varphi(n)/n$ is bounded below. | Explicitly covers the stricter convention too. No fixed positive lower bound for $\varphi(n)/n$ exists over all indices. Even granting abc, the stated theorem alone leaves a gap. |
| [Fibonacci quotient preprint](https://doi.org/10.5281/zenodo.22862688) and [odd primitive divisors of Fibonacci terms](https://doi.org/10.5281/zenodo.23619132). Abstracts | Odd multiplicity for restricted families of indices | Sequence-specific or index-specific results. |
| [Wei Xie](https://doi.org/10.5281/zenodo.25310079), [Minh Khoa Pham](https://www.semanticscholar.org/paper/CorpusID:298649775). Abstracts | Simple primitive prime matchings over families of bases and strong Zsigmondy criteria for rational cyclotomic values | Bounds under abc or spectral hypotheses with order, height or totient restrictions. |
| [OpenAI abc](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-abc-conjecture-December-11-2026/paper.pdf) Theorem A, [EMW](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf) Theorem 3.5 and §15, [absolute spectral heights](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) Corollary 3.5 and Theorem 10.9. Manuscripts | Effective height estimates, simple prime factors and non-Wieferich counts | Upstream inputs. The two different 3.5 statements have different field and flag conventions. The spectral draft cites EMW specifically. |
| [Pham's Kummer cover project](https://github.com/robertkohahimn/cyclotomic-hexagonal-kummer), [Pineda Montoya's formalization](https://github.com/sapinedamo/fermat-powerful-lean), [hyperbolic Lucas formalization](https://github.com/Magicalliuning/lucas-fibonacci-radical-powerful-abc-lean). Repository descriptions | Effective simple primes for power sums or differences, powerful Fibonacci/Lucas terms and related Lean work | A result on $a^n-b^n$ or a non-powerful term need not give order exactly $n$. The last repository restricts to $D>0$. No builds of those repositories were attempted. |
| [Ogarko (December 2026)](https://arxiv.org/pdf/2612.36233) Theorems 1.1–1.2 | Positive lower density of non-Wieferich primes for base 2 | Prime density differs from covering every large rank. |
| [Ercan (December 2026)](https://api.datacite.org/dois/10.5281/zenodo.25482904). Registered abstract | Explicit lower bound on the simple primitive product for all sufficiently large indices | Direct overlap, discussed first. |

## Search protocol and limits

The [TSV](search39.tsv) records exact URLs, title row counts and failed queries for the main pass. The query families included Lucas sequences, primitive divisor multiplicity, simple prime divisors, Granville, powerful terms, squarefree parts, cyclotomic values, Wieferich phenomena, spectral heights, abc and uniform Zsigmondy. I checked references in Granville and Riasat, looked up Granville's citation graph, checked the version metadata for Ercan, and searched GitHub for relevant proofs and OpenAI's pinned and current manuscript catalogues.

| Main pass | Title records retrieved, including repeats |
|---|---:|
| arXiv | 1,040 |
| Semantic Scholar, including a citation query | 862 |
| zbMATH Open | 641 |
| Crossref | 619 |
| DataCite | 444 |

The 3,606 rows gave 2,628 title keys after lowercasing and removing characters outside ASCII letters and digits. A keyword screen on titles and available abstracts or keywords flagged 134 keys for triage. Broad queries bring irrelevant material. Counts measure retrieval, not distinct papers read or proofs verified. Supplemental checks included a further Semantic Scholar phrase search, the AIRR search index and Ercan's public ORCID bibliography. Some searches were capped at one page, OpenAlex had no remaining keyless budget and some Semantic Scholar and zbMATH requests failed. The search cannot exclude unindexed work, material behind access restrictions or unpublished results.

A defensible description today is “We give a Lean-verified uniform effective theorem for a simple primitive divisor of a Lucas term, and investigate a smaller explicit cutoff using spectral heights.” The claim for **every index above 30** remains unresolved here.
