# Primitive divisors of odd multiplicity for real Lucas sequences

[Reader's guide](../reader-guide.md) · [Main proof, six pages](paper.pdf) · [Source](paper.md) · [Extension to 11 and 13](eleven.pdf) · [Source](eleven.md)

**Proposed classification.** Start at $0,1$ and use $U_{n+2}=P U_{n+1}+C U_n$ for coprime integers $P>0,C\ne0$ with $P^2+4C>0$. At every index in the diagram a prime dividing neither the discriminant nor an earlier positive-index term occurs with odd exponent. The sole proposed exception is $P=2,C=1,N=30$.

![Five starting indices, multiplying primes and examples](families.svg)

**Addendum.** For $q=11$ or $13$ the same conclusion holds at every $2^a q^b$ with $a\ge0,b\ge1$, without exception. The primes are taken separately. A product such as $11\cdot13$ is outside this assertion.

![Each row doubles to the right and multiplies by its own odd prime downwards](powers.svg)

## How to review the proof

Read §§1–3 for the mathematics of the recurrence. The key arithmetic restriction is that $C/P^2$ has a square denominator in lowest terms. The quartic factor produces four simultaneous square conditions over a degree-four field. Keep three to construct an elliptic curve and retain all four when testing residues. In the addendum we have five or six conditions.

Sections 4–5 give the two steps that require finite checks. Use PARI/GP 2.17 and Python 3.10 or later, with assertions enabled. No third-party Python package is needed. Run from this folder.

~~~sh
gp -qf descent.gp
python3 local.py
python3 eleven.py
python3 thirteen.py
python3 replay.py
~~~

* [Descent](descent.gp) verifies the field data and upper bounds. Compare [the transcript](descent.txt), including the final line confirming all 152 supplied abscissas. GP can continue after an error, so check for errors as well as the last line. The stack-size message is normal. The sample coordinates are listed **highest power first** for GP. Each gives a point over the relevant completion. The program checks local squareness and independence. The dimension formula in §4 proves that the resulting span suffices. The original search used random trials. The file now contains the successful inputs explicitly.
* [Local test](local.py) checks the nine curves in the main text. [Five-dimensional](eleven.py) and [six-dimensional](thirteen.py) tests supply the extra eight curves. The Python vectors are **constant term first**. The field generator, the identities from the recurrence and the displayed points are checked exactly. Compare [degree four](local.txt), [degree five](eleven-check.txt) and [degree six](thirteen-check.txt). In the local routines `P,Q` are the Weierstrass coefficients, separate from the Lucas parameters. Twist 1 means the nontrivial choice of $T$ in the corresponding paper.
* [Second multiplication algorithm](replay.py) replaces division polynomials by chords and tangents, working in each component at split primes. It agrees on 176, 130 and 60 evaluations respectively. See [output](replay.txt). It shares data and ring operations with the first algorithm. This tests one specific source of error. Independent verification of the curves, rank arguments and local proof remains valuable.

**Example to reproduce.** The untwisted row for 30 uses $p=7$. The two directions span 49 vectors in a space of 2,401. All ten candidate disks are tested. Only the two signs at $x=1/4$ survive, and their differential directions are outside the span. The uniqueness argument on paper is indispensable. Testing digits alone cannot exclude a second answer much farther out.

These files are research drafts for review. The older Fibonacci, Pell and Lucas sign arguments are not dependencies. The project used Astra 6.3 extensively, with ChatGPT and Codex assistance on these extensions. No end-to-end formal proof or priority claim is intended.

**Next question.** The remaining indices of totient twelve are 21 and 42 after including the [doubled families](../nine/doubled.pdf). A [short calculation modulo 5](frontier.md) eliminates one possible square class at both. The classifications at those indices remain open in this project.
