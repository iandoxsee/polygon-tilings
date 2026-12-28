# A beginner’s tour of polygon tilings

A tiling covers a region with pieces whose interiors never overlap. A dissection starts with the region and asks where to cut it. You can usually picture both with paper and scissors. The rules about the pieces are what make the puzzles different.

[Download all 46 illustrations for offline viewing](https://github.com/iandoxsee/polygon-tilings/raw/refs/heads/main/guide/polygon-tilings-gallery.zip) (135 KB ZIP). Unzip it and open the HTML file.

**Three places to start** · [Count five domino arrangements](#2-aztec-pillows) · [Find the repeated piece](#8-equal-areas-in-a-regular-hexagon) · [Try a puzzle with no legal moves](#1-frozen-tilings)

[Main notes](README.md) · [Six explorations](#six-explorations) · [Reading the evidence](#reading-the-evidence)

## Reading the evidence

Ian Doxsee made heavy use of **Astra** throughout these investigations, including mathematical reasoning, proof drafts, programming, experiments and explanations. The notes invite independent review. Here are three different questions worth asking as you read.

1. **Does this example work?** A list of coordinates lets you check whether the pieces fit and have the advertised sizes.
2. **Are there other possibilities?** Even a program that checks every entry in a list needs an argument explaining why the list includes every possible case.
3. **Does the argument work at every size?** A pattern can hold for thousands of tests and fail later. Look for the step that handles an arbitrary size. An earlier paper may supply that step. The [literature notes](LITERATURE.md) explain which results we use.

Two pieces are *congruent* if you can line them up exactly by moving, turning or flipping one. A *translation* means sliding alone. In an *edge-to-edge* tiling, where two tiles share a positive length, they share a whole edge of each. Some notes allow a corner to land partway along another edge. That distinction changes which tilings are possible.

## 1. Frozen tilings

**Can you change one arrangement into another without lifting the entire puzzle?** The local move swaps a triangle and a square for a shifted triangle and two thin diamonds, or reverses that swap.

![The same outline filled in two different ways with triangles and thin diamonds](flips/frozen.svg)

Try to make the first move. Neither drawing has a square, so the forward move is impossible. Look for a triangle with two diamonds in exactly the arrangement needed to reverse the move. Neither drawing has that arrangement either. We call such a tiling *frozen*.

The proposed construction gives a twelve-sided board with any requested number of frozen tilings, starting at two. The rule allows thin diamonds in both starting and ending arrangements. Requiring only squares and triangles there leaves a different question open.

[Inspect the two arrangements](flips/README.md) · [Count the layers](flips/layers.md)

## 2. Aztec pillows

**How much information do we lose by counting only the total number of tilings?** Take four dominoes and a 2 by 4 board. That board is the order-two Aztec 3-pillow. Larger pillows have stepped ends.

![All five ways to tile a two by four board, with zero, two, two, two and four vertical dominoes](guide/pillows.svg)

Read the pictures left to right. Give a tiling one factor of *t* for each vertical domino. The five pictures together contribute

$$1+t^2+t^2+t^2+t^4=1+3t^2+t^4.$$

The coefficient 3 tells you that three tilings have two vertical dominoes. Substituting 1 for *t* gives the total, five. The order-three pillow has 20 tilings. Five divides 20, yet the order-two polynomial does not divide the order-three polynomial exactly.

The project asks what the two polynomials have in common. Think of the greatest common divisor of 12 and 18, which is 6. Polynomials also have a largest common factor, normalized here to start with 1. To use the proposed formula, add three to each order. Even when those shifted numbers have no common divisor above one, there is a surprise. Shifted orders 7 and 12, meaning actual orders 4 and 9, share the factor $(1+2t^2)^2$.

The proof assumes David Ihle’s product formula. A separate program counts from the boards and checks 1,683 comparisons across the full polynomial and its two parts through shifted order 36.

[Start with divisibility](pillows/README.md) · [See all the exceptions](pillows/gcd.md)

## 3. Staircase ribbons

**Can a piece cover an infinite floor yet fail to cover every finite rectangle?** Start in one square of graph paper. Step right, up, then right, shading every square you visit. You now have a four-square ribbon with two turns.

![A bent ribbon and the overlap forced above a pair of bottom contacts](ribbons/contact.svg)

To cover the plane, label every square by the remainder of its column number plus its row number on division by four. Your ribbon hits all four labels exactly once. Slide copies so that their starting cells occupy all squares with the same label. Each cell gets covered once.

Now put a wall at each end of a bottom row. A tile touching that row must stick out to one side higher up. The leftmost one has to reach right and the rightmost one has to reach left. Somewhere two neighbors reach toward each other. Their columns force them to overlap. The argument extends to every ribbon made by stepping right and up with at least two turns, even if copies can be rotated or reflected.

[Follow the collision proof](ribbons/README.md) · [What if only one corner is closed?](ribbons/quadrant.md)

## 4. Seven triangles in a dart

**How do you cut a shape with an inward corner into equal areas?** The dart’s long tip sits at coordinates $(a,a)$. In this example the parameter is $a=41/26$.

![Seven equal areas in a dart, grouped into one, two and four triangles](darts/seven.svg)

First make three large triangles whose areas are in the ratio 1 to 2 to 4. Leave the smallest alone. Split the next base in two and the largest base in four. Join each division point to the opposite vertex. Triangles with equal bases and the same height have equal area, so you have seven equal shares.

Why 41? Within this particular cutting method, the largest possible numerator of the reduced fraction for an odd number $N$ of pieces is proposed to be $N^2-8$. At seven that gives 49 minus 8. Other cutting methods have more freedom.

[Reproduce the cut](darts/README.md) · [See what changes with nested cuts](darts/growth.md)

## 5. Forty copies of one triangle

**Can forty identical triangles with three unequal sides fill one equilateral triangle?** Earlier results leave just one candidate shape, with sides 5, 7 and 8, on a board of side 40. You may flip pieces, and corners can land inside other edges.

The corners force just two ways to read the edge lengths along a board side, starting at its 8 end. Both rows add up to 40.

```text
A    8  5  7  7  8  5
B    8  8  7  7  5  5
```

![In the second arrangement two edges of length seven make a straight segment blocked at both ends](forty/forty-B.svg)

In the second row, a length of 14 gets trapped between two endpoints. Nothing on the other side can extend past either end. Try making 14 by adding 5s, 7s and 8s. Only 7 + 7 works. But the required corner angle cannot touch an edge of length 7 on this tile. The first row runs into a similar obstruction at length 7. The argument uses identical pieces throughout.

[See both diagrams and the corner argument](forty/README.md)

## 6. Which other triangle counts work?

![Four equilateral triangles divided in two or six make eight or twenty-four congruent pieces.](guide/counts.svg)

**Try drawing 24 pieces.** Join the midpoints of an equilateral triangle to get four smaller equilateral triangles. In each one draw the three lines from a corner to the midpoint of the opposite side. Each small triangle splits into six identical right triangles, giving 24 in total.

Dividing each board side into $m$ equal parts gives a grid of $m^2$ small equilateral triangles. Cut each into two or six to get $2m^2$ or $6m^2$ copies. Taking $m=4$ in the second recipe gives 96.

The difficult claim is that these recipes account for every possible count through 134. The project narrows the candidate shapes and supplies ten saved searches with a separate program for checking the rejected branches. The extension through 159 uses an external result at 135.

[Read the classification](scalene/argument.md) · [Replay the exclusions](scalene/README.md)

## 7. How many different sizes fit?

**Fill a hexagon with 20 equilateral triangles and try to use as many distinct side lengths as possible.** Two pieces may have the same size if they point in opposite directions. Pieces that match by sliding alone are forbidden.

![An irregular hexagon made from twenty equilateral triangles of sixteen sizes](triangles/examples/hexagon20.svg)

The example has 16 sizes. In the [coordinate list](triangles/examples/hexagon20.json), look at the last number of each triple. The sign tells you the orientation. Both 25 and −25 occur, so those two pieces count as one size. The same happens with 102, 17 and 21. Those four repetitions explain why 20 tiles give 16 sizes. This hexagon may have unequal sides.

[Inspect four constructions and their upper bounds](triangles/README.md)

## 8. Equal areas in a regular hexagon

**Can six pieces have equal areas and six different shapes?** Cut along the lines of triangular graph paper. Every piece must be convex, meaning that the segment joining any two of its points stays inside it.

![Three six-piece layouts. Letters mark congruent pieces within each board. The right board contains A twice and four other shapes](guide/hexagons.svg)

First join the center to all six corners. That gives one shape used six times. In the middle drawing each of three shapes occurs twice. The last drawing gets closer. The two A pieces still match after turning or flipping.

The proposed catalogue has five layouts for five pieces and eighteen for six, after ignoring scale, labels and symmetries of the board. Every layout repeats a shape. The direct check verifies the 23 drawings. A separate argument is needed to show the catalogue is complete. Other researchers also report exclusions at these counts.

[Inspect the layouts and the two kinds of verification](hexagons/README.md)

## 9. Seven rectangles with almost equal areas

**Cut a large rectangle into exactly seven smaller rectangles.** Every side length must be a positive integer. A 2 by 3 piece and a 3 by 2 piece would be duplicates, which are forbidden. Score the result by subtracting the smallest area from the largest. This score is the *defect*.

![A seven-piece cut of a 1638 by 585 rectangle with the dimensions of each piece](mondrian/seven.svg)

Try two of the products. The long top piece has area $1329 × 103 = 136887$. The central piece of size 655 by 209 has area 136895. All seven areas lie between these extremes. The defect is just eight.

As both board dimensions grow, how low can the best score repeatedly get? The proposed answer for seven pieces is 8 for nonsquare boards and 280 for squares. Some board sizes can be much harder. Fixing the piece count matters.

[See how the families of boards are constructed](mondrian/README.md)

## 10. Repetitions in domino formulas

**How many ways can you tile a long rectangle?** For a board two cells high, consider the left edge. Either a vertical domino fills it or two horizontal dominoes fill the first two columns. Removing them leaves a shorter board. Adding the counts for the two shorter lengths gives the next one.

![Four example widths with prime factors and tests for repeated roots.](dominoes/widths.svg)

**What does the new work tell us?** Imagine making a list of the terms in the counting formula. At width 13 there are 128 entries but only 112 different values. Each repeated value lets us shorten the rule. The [manuscript](dominoes/manuscript.pdf) explains why we think we can predict that saving at every width. We used three different programs to check the large arithmetic step.

There is another way to group the list. Some entries have to travel together if we want each group to give a polynomial with rational coefficients. At width 6 all eight values are different, yet they can be grouped into two singles and two triples. At width 9 all 32 have to stay together. The [irreducibility test](dominoes/label-orbits.md) tracks the sign choices in the formula to find these groups when the roots are distinct.

The [Lucas and Paley work](dominoes/lucas-paley.md) comes in when we try to recognize those groups more quickly. The relevant numbers come from a recurrence like the Fibonacci rule. For dominoes, start with 0 and 1 and double the latest number before adding the preceding one. We test whether multiplying a particular factor by a prime could make it a square. The new search covers that sequence and seven relatives. It leaves open whether the factor alone can be a square at any new index.

**Try a width yourself.** Save the [offline calculator](https://github.com/iandoxsee/polygon-tilings/raw/refs/heads/main/dominoes/width-lookup.html) and open it in a browser. Start with 23. Adding one gives 24, one of the numbers in the [family table](dominoes/sign-families.tsv). Now try 215. Adding one gives 216, which is 24 times a square. These two widths split for the same reason. There are 199 starting numbers in the range we checked, including 2, 24, 136 and 264. Before using the table, always check whether 7 or 30 divides the width plus one. Either gives a split on its own.

The [density estimate](dominoes/sign-bound.md) asks how often this happens as the range grows indefinitely. One possible source of exceptions costs fewer than 17.2 per 100 million in the limit, according to the draft. That leaves a separate problem of finding any new ordinary square factors in the Pell sequence.

For widths above two the counting rules get complicated. One way to package them uses a fraction made from polynomials. A *root* is a number that makes a polynomial zero. The denominator can contain the same root twice, just as $(x-2)^2$ does.

This project studies Stanley’s explicit denominator before cancelling factors. Add one to the width. Multiply together the distinct primes in that number, using each once. For width 55, adding one gives 56. Removing repeated factors gives 2 × 7 = 14, which signals a repeated root. For width 11 we get 12, then 2 × 3 = 6, which gives simple roots.

Our [new draft](dominoes/all-widths.md) proposes that repetitions occur exactly when the width plus one is divisible by **14 or 30**. In each group of 210 consecutive widths, 15 pass the test for 14, 7 pass the test for 30, and one passes both. That leaves 189 widths with simple roots. This conclusion still needs independent review.

Does a repeated root actually change how many earlier counts you need? Yes. Imagine labeling 128 cards with the terms of the formula for width 13. Cards with the same base can be combined because they grow in exactly the same way as the length changes. The weights are all positive, so every distinct base survives. There are **112 different labels**. This cancellation is already in [Guo and Tao’s Remark 5](dominoes/priority.md). If you count only even board lengths, the corresponding order is 56. At width 29, 32,768 cards collapse to **24,576 labels**. The [classical formula](dominoes/stanley.md) explains why this works, and the [earlier count](dominoes/orders.md) covers widths through 999,999. For [one infinite example](dominoes/orders.md#6-an-infinite-family-with-both-sources-of-repetitions), start with any positive power of 210 and subtract one to get the width. Exactly 21 of every 32 terms remain on average after matching labels.

**How can a small check say something about a huge board?** Suppose the width plus one is 14 × 1009. The proposed [direct proof](dominoes/lift.md) says that adding 1009 as a factor produces many separate copies of the old list of labels. Each copy has the same share of duplicates and different copies cannot overlap. So the fraction of labels left after combining matches is still 7/8. The first argument worked for primes above 1,000. The [refinement to 317](dominoes/lift317.md) uses the fact that the largest constraints must form a chain. The [next test](dominoes/lift97.md) lists possible positions for the terms of a square root, bringing the bound down to 97. For smaller primes there is a limit to how many times we need to use each one. The [finite check](dominoes/four-primes.md) then handles all choices of up to five different small primes. The [new bound of 53](dominoes/lift53.md) puts all remaining choices within reach. The programs reuse tables of remainders to check 247,726,076 cases. [See what was checked](dominoes/all-widths.md#reproduce-the-computation).

**Two more ways to count.** Pick a tiling, then independently pick a second tiling of the same board. If there are D possibilities for each, there are D² ordered pairs. In a product of two copies of the formula, each position can select its positive term zero, one or two times. At width six that gives 3 × 3 × 3 = 27 labels. Two of those labels match, leaving **26**. The [manuscript](dominoes/manuscript.md) explains the proposed general rule.

Imagine wrapping a strip around a tube and joining its two long edges. Count the tilings at lengths 0, 2, 4 and so on. At circumference 15, the usual 128 terms shrink to **120**. This [earlier observation](dominoes/priority.md) fits a proposed rule for all odd circumferences. Every multiple of 15 keeps 15 out of 16 terms. The [direct board checks](dominoes/moments.js) test the first seven odd circumferences from 3 to 15.

**Why can a weight matter?** On a two-by-two board one tiling has two vertical dominoes and one has none. If each vertical domino has weight x, their combined weight is x² + 1. We study the same sum on longer boards. At width 11, setting x = √5 makes eight pairs of terms in the usual 64-term formula coincide. The [weighted note](dominoes/weights.md) explains how the remaining 56 can be counted.

**What are boundary states?** A partly filled board can have dominoes sticking into the next column. Mark the rows they occupy. With six rows there are 64 possible patterns. A single recurrence working between all pairs of patterns needs 32 earlier terms at weight 1, even though the usual empty-to-empty count needs only eight. [See the transfer matrix and even cylinders](dominoes/spectrum.md).

**What changes in a maze?** Connect neighboring cells so every two cells have exactly one route between them. You have built a spanning tree. In the [formula for counting these mazes](dominoes/grid-trees.md) some terms carry minus signs. At 15 rows, 16,384 choices give 12,288 distinct growth rates. The positive and negative contributions at 2,048 of those rates cancel completely. This leaves a shortest rule using 10,240 earlier counts.

**What if a maze can have separate regions?** Mark one root cell in each region and assign a factor to each mark. This counts [rooted forests](dominoes/curves.md). At three rows the usual eight terms drop to six at one special positive weight. The draft shows how to find exceptions near any desired positive weight by allowing the width to change.

**What does a twist do?** Join the ends of a paper strip, either straight or with half a turn. At six rows, using even lengths, the cylinder needs 19 earlier counts and the Möbius strip needs seven. Joining the long edges as well gives the [torus and Klein bottle cases](dominoes/surfaces.md). The counts change because the twist reverses which rows meet.

**What if the pieces cover three cells?** A [straight tromino](dominoes/bars.md) can stick into the next two columns. We track both columns and use the empty profile to count finished boards. When we count every length, the shortest rule uses 786 terms at 11 rows and 783 at 12 rows. At 11 rows, restricting to lengths divisible by three changes the order to 262.

**Where do Pell numbers enter?** Start with 0 and 1. To get the next number, double the last number and add its predecessor.

~~~text
Index                  1    2    3    4    5    6     7    8
Pell number            1    2    5   12   29   70   169  408
Primitive part         1    2    5    6   29    7   169   34
~~~

At index six the smaller divisors are 1, 2 and 3. Divide 70 by their primitive parts, giving 70 ÷ (1 × 2 × 5) = 7. At index seven the primitive part is 169, a perfect square. At index 30 another square appears. Robinson asked whether any others occur beyond the trivial starting value. These numbers also appear when we multiply together related square roots from the domino formula. A prime occurring an odd number of times can help distinguish different choices of signs.

The [new investigation](dominoes/pell-result.md) tackles the question in two ways. A computer checks every index through 4,294,967,295. The proposed proofs cover other indices that can be arbitrarily large, such as 6 times a prime raised to the hundredth power. The newer argument below treats all pairs of distinct primes.

**What if the index is the product of two primes?** The [two-prime test](dominoes/pell-pair-powers.md) uses the remainders of both primes when divided by small numbers. Each test rules out some combinations. The surviving combinations fit together so tightly that at least one prime would have to exceed $10^{90}$, even when the primes can be repeated. The distance between the primes also matters. For example, when their difference is four, the neighboring numbers three and five rule out a square even for primes larger than the cutoff. The [earlier twin-prime test](dominoes/pell-twins.md) showed just how far apart in size a hypothetical example would be from the ones we can calculate directly. Even the smaller prime would have over 100,000 digits.

**How do we get past that limit?** Take the primes 3 and 5. Multiply them to get 15. The fifteenth Pell number is 195025. Dividing out the third and fifth Pell numbers gives $195025/(5\times29)=1345$, between $36^2$ and $37^2$. For much larger primes, writing out the number becomes impractical.

The [new draft](dominoes/pell-twin-symbol.md) uses a test that returns a plus or minus sign. A square has to give a plus. A fixed test can miss some pairs, so we build the test from the number halfway between the primes. A rule called quadratic reciprocity lets us exchange the two numbers in a test while keeping track of the sign. After a few exchanges we find that infinitely many pairs share the same sign. Every group we need gives a minus. That would rule out a square for twin primes of any size.

**What about primes far apart?** For each prime above 3, look one step to either side. One of those neighbors is divisible by four. Count how many times you can halve it before getting an odd number. For 17 we halve 16 four times. For 47 we halve 48 four times. The counts agree, so the [proposed sign formula](dominoes/pell-matched.md) rules out a square for the primitive Pell factor at $17\times47$ and at every index built from both primes. This works at any distance and covers about one third of prime pairs in the long run. A [second argument](dominoes/pell-levels.md) now combines several tests. It proposes that any two distinct primes above 7 work when their counts differ by at most ten. For example, 17 and 12289 are thousands apart. Their neighbors 16 and 12288 can be halved four and twelve times, respectively. The difference of eight puts them inside the new rule. This condition covers about 99.93% of prime pairs in the long run. It leaves pairs with arbitrarily large differences to investigate.

**What if there are more primes?** The [eight-position test](dominoes/pell-eight.md) uses the same halving counts. For $3,7,23$, the neighbors $4,8,24$ give counts $2,3,3$. Assign the smallest count a weight of 1. Each extra halving doubles the weight. Here we get $1+2+2=5$. The new draft shows that a total of five guarantees a nonsquare for the primitive factor. This works at $3\times7\times23$, at $3^{11}\times7^2\times23^{100}$ and even at twice either number.

Why five? Imagine eight numbered positions on a circle with two marked spots. Each prime makes a shifted copy of the current pattern. A total weight of five guarantees that the marks are hit an odd number of times. A square would require an even number. Other totals can give inconclusive answers. The [calculator](dominoes/pell-eight.py) also checks cases where the starting position matters.

**How did the two-prime argument change?** The [new proof](dominoes/pell-bridge.md) uses both primes together. Picture a circle with one light at every position. A light comes on when doubling changes a certain sum modulo four. In the hardest case, a square would force each light to be the exclusive-or of two others. Five small equations make the lights repeat every nine steps. The circle has a number of positions coprime to nine, so all lights would have to agree. The light at zero is off.

Why must at least one light be on? The [eta-function argument](dominoes/pell-doubling.md) compares paths of fractions with the paths obtained by dividing them by two. If all lights were off, a certain power series would have a common denominator for every coefficient. Its explicit expansion requires arbitrarily large powers of two. The contradiction is what rules out the square.

**How far does that reach?** The [many-prime argument](dominoes/pell-many.md) also works on odd indices with three or more distinct primes. At 105 the nine-step repetition could leave three different lights. The proof shows all three are off. Together with the known prime case and the prime-power estimate, the proposed result leaves 7 as the only odd index above 1 giving a square.

**What does testing a proof mean here?** Trying the first million numbers could miss a square at a later index. The [consolidated draft](dominoes/pell-manuscript.md) gives a reason that a finite set of tests would cover every index. For example, it shows how a pattern at 30 and its multiples can be checked using [four rows of small numbers](dominoes/review/even-review.md#6-a-four-residue-certificate-for-3-and-5). The [audit](dominoes/pell-audit.md) separates the two computer calculations that the proof needs from the extra examples we used to look for mistakes. [Le’s earlier work](dominoes/pell-literature.md) appears to cover the branch with one odd prime.

**Why might the list end at 7 and 30?** Imagine giving each position around a circle a light that is on or off. If a new square existed, certain pairs of lights would have to agree. In one large family, the rules make the pattern repeat every nine steps. On a circle of 77 positions, repeatedly stepping nine places reaches every light. Since the starting light is off, they would all have to be off. A second argument using an infinite product says at least one has to be on. For other indices the rules change. At 30 the rules allow a square, and the arithmetic gives exactly 961. The [proposed classification](dominoes/pell-classification.md) explains how each case is handled. It still needs expert review.

**What happens if one prime is 2?** The [new proof](dominoes/pell-two.md) treats all powers of 2 times powers of any one odd prime. Use a related sequence $X$ that starts at 1, 1 and follows the same rule as the Pell numbers, giving 1, 1, 3, 7, 17, 41, 99, …. For example, at index $12=2^2\times3$ the primitive factor is $X_6/X_2=99/3=33$. The proposed proof rules out a square for every such index. In the hardest range, assuming a square would produce a nonzero fraction smaller than the smallest possible step allowed by its denominator. The [audit](dominoes/pell-two-audit.md) checks this argument and repeats the finite computations with a separate implementation.

**Could two different terms have a square product?** Strip away every square factor from each number. For instance, 99 becomes 11 because 99 is 9 times 11. Two numbers multiply to a square exactly when the parts left over are the same. The [associated Pell classification](dominoes/pell-companion.md) proposes that for the sequence starting at index 1 with 1, 3, 7, 17, 41, 99, those leftovers never repeat. The proof handles even the case where neither index divides the other by first finding the greatest common divisor of the two terms. Index 0 is excluded because its value is also 1.

**Can we handle any two odd primes?** The [sign-list argument](dominoes/pell-symmetry.md) turns this into a question about shuffling a list. Each prime has its own list of plus and minus signs. For example, in the list for 17, multiply the position numbers by 41 and take the remainders after division by 17. Position 1 goes to 7, where the sign is different. A square would require the signs to agree everywhere. That one mismatch rules out every positive power of 17 times every positive power of 41 as an index for a square.

For a prime that is 3 modulo four the rule uses its negative as the multiplier. We would like to prove that for every prime above 7 only multiplication by 1 or possibly −1 can preserve its entire list. Then the smaller prime in any pair would always change a sign in the larger prime's list, apart from a few small cases checked directly. That last step is open.

**Can the total be larger than five?** A [second weight rule](dominoes/pell-weights.md) fixes the starting scale. Square each distinct odd prime and subtract one. Keep dividing that number by two until it is odd. The first three divisions are free. Start at 1 and double the weight for each extra division. For 17 we get 288, then 144, 72, 36, 18 and 9. That gives two extra divisions and weight 4. For 3 the weight is 1. Their total of 5 works, and so do 3, 9, 17 and every subsequent power of two plus one. The proof works for both the odd index and its double. You can repeat either prime without changing the weights.

**How can we understand the signs themselves?** We found three ways to approach that question.

* The [counting rule](dominoes/pell-floors.md) puts numbers around a circle. For the prime 17, the first half contains the remainders 0 through 8. At position 7 the rule generates twelve remainders, of which five land in that half. Five is odd, so the sign is minus.
* The [rank argument](dominoes/pell-rank.md) asks how many independent choices of plus and minus signs a related collection of numbers can produce. At 29 we have 11 independent choices out of 14. That already rules out every unwanted shuffle of the Pell list for 29. We still need a general lower bound.
* The [period argument](dominoes/pell-periods.md) uses distances measured by integrating a single function from the theory of modular forms. After normalization, these give integers. Their remainders modulo four encode the signs. That lets us ask whether a proposed shuffle could preserve those remainders.

**Could all the signs look the same?** At 7 they do. For every prime above 7, the [new argument](dominoes/pell-both.md) finds both signs among the nonzero positions. That rules out any shuffle that moves a single position through all the others. A shuffle can still break the list into shorter cycles, with each cycle all plus or all minus.

The [crossing test](dominoes/pell-dedekind.md) counts how many points move into the second half of a circle. When we compare two such counts, the remainder after division by four tells us a sign. The [short-cycle proof](dominoes/pell-three.md) uses seven equations about these counts. Under its conditions, a shuffle in cycles of three could preserve the list only if consecutive signs agreed. That would make the entire nonzero list constant, which the first proof excludes. Other shuffles still need work.

**Can the two primes help each other?** Take 13 and 61. Cube 13 and divide by 61. The remainder is 1. Swapping the primes gives 1 again. The [two-way cubic proof](dominoes/pell-cubic.md) works whenever both remainders are 1 or one less than the divisor. The key is that the two conditions together narrow down which numbers the primes can be. This lets us find a contradiction even without solving the symmetry question at each prime individually.

**What does the new test for the larger prime do?** Subtract one from 41 and remove all the factors of two. That leaves 5. Doubling twice from 1 gives 4, which is one short of 5. The [reciprocal-root argument](dominoes/pell-reciprocal.md) uses this to match pairs of polynomial roots in the signature formula. It then reduces the sign question to a pattern of plus and minus intervals on a circle. Its biggest repeating waves restrict the possible shuffles. A separate argument with four copies of the circle rules out the last case.

**Why keep studying one prime?** Label a circle with plus and minus signs. Multiply every position number by the same number and wrap around the circle. If every sign lands on a matching sign, that multiplier is a symmetry. A square at two odd primes would require compatible patterns at both primes. We can try to rule out the combination even while [the exact symmetries of a single circle](dominoes/pell-symmetry.md) remain mysterious. The [new restrictions](dominoes/pell-result.md#restrictions-on-one-prime-symmetries) ask what arithmetic properties a surviving symmetry would have to possess.

**What can we say about a new Pell square?** The [modulo-seven test](dominoes/pell-seven.md) starts with the prime factors of the index. Set aside the two known examples, 7 and 30. If the index contains two copies of 7 or a prime like 13 or 29 that is one away from a multiple of 7, this test leaves the question open. Otherwise the proposed proof rules out a square.

Here is why seven helps. Group the nonzero remainders in pairs that add to seven. That gives three boxes, labelled 1 and 6, 2 and 5, and 3 and 4. Start with one counter. Each allowed odd prime other than 7 makes a copy of each counter and moves the copies around the boxes by one or two places. Cancel pairs in the same box. After the first move exactly two boxes have counters, and that stays true however many moves you make. For most cases the proof gives each box a different pair of signs. The two occupied boxes must disagree on a sign, which rules out a square. The case of twice an odd number needs a larger version of the game.

**Can the number of primes grow forever?** A [different test](dominoes/pell-thirteen.md) uses remainders after division by 13. For example, take as many distinct odd primes as you like, at least two, each with remainder 3, 4, 9 or 10. Multiply them together, repeating any of them as often as you like. The draft rules out a primitive Pell square at the resulting index. It uses six positions and two different signs. One test can miss a square obstruction that the other detects.

**Can the same idea help with other sequences?** Fibonacci numbers add the previous two terms. Pell numbers double the most recent term first. Both belong to a family called Lucas sequences. When a prime first appears in one of these sequences, it might divide that term once, twice or many times. The prime 13 first appears in the seventh Pell number, 169, where it occurs twice. Finding a new prime with odd multiplicity would immediately rule out a square. Our [Lucas and Lehmer draft](dominoes/lucas-density.md) proposes that such a prime exists at almost every index, with a similar test for cubes and higher powers.

**Why repeated factors matter.** Consider an index $p q^3$ for distinct odd primes. Increasing $q$ spaces out the terms in a square-root approximation. The [new proof](dominoes/pell-next.md) combines two approximations so that a difficult coefficient cancels. For $q\ge10001$ the remaining error is too small to allow a square, however large $p$ is.

**What if we use the same primes more than once?** Suppose the two primes differ by two. The [new argument](dominoes/pell-twin-symbol.md) covers $pq$, $p^2q$ and $pq^2$ directly for twins above 3. The [earlier approximation](dominoes/pell-twins-powers.md) handles larger total powers, with a few small cases checked directly. Together they cover all positive exponents. For the domino problem, when the width plus one has just these two prime factors, the proposed classification says Stanley’s original polynomial factors over the rationals exactly when one of them is 7. For the [Lucas finiteness result](dominoes/lucas-units.md), imagine allowing only 2, 3, 5 and one other prime in an index. The extra prime can change at each attempt. Even with no limit on repeats, the argument would leave only finitely many squares for the primitive factors of Fibonacci or Pell numbers. It does not list all of them.

**Why do we also test a prime times a square?** Suppose the primitive Pell factor is $q$ times a square. Then multiplying it by $q$ makes a square, and the only prime appearing an odd number of times is already in the index. That is a problem for the domino proof. The [finite-field argument](dominoes/pell-pair-powers.md#3-the-remaining-square-class-via-a-finite-field) shows that for odd $p<q$ this can happen only when $q$ is very large compared with $p$. It uses a pattern of square and nonsquare differences between remainders.

**Can one check cover infinitely many indices?** The [general Paley test](dominoes/paley-rank.md) removes all copies of the largest prime $q$ from an index, leaving $r$. If $q$ times the primitive factor is a square, then the first Pell number divisible by $q$ must occur at $r$. Every preceding positive Pell number must be a square remainder modulo $q$. For example, modulo 17 the first few terms are 1, 2 and 5. No square leaves remainder 5 modulo 17. This rules out 17 as the troublesome prime, however many times it occurs. The [prime sieve](dominoes/paley-sieve.md) combines this idea with one additional calculation for a surviving prime.

**What if one prime dwarfs the others?** At index $p^2q$ the [smaller-field proof](dominoes/pell-radical.md) moves one copy of $p$ inside a power. This means the argument can use the $p$th roots of unity instead of the $p^2$th roots. The revised calculation lowers the ceiling on how large $q$ could be if the primitive factor were a square. That ceiling is still exponential in $p^2$.

**Why do extra twos help?** For $8p^2q$ the distinct primes are $2,p,q$. Once we remove one of each we still have $4p$ left. That number determines how fast the error in an approximation shrinks. The [new calculation](dominoes/pell-shifts.md) needs it to reach $1.58(p+q+1)$ when both primes are at least 10001. It does when $p>q$. The index $p^2q$ leaves only $p$, too small for that test.

**How many pairs might still fail?** Choose two different primes up to $X$. Test $pq$, $p^2q$, $pq^2$ and every other combination of positive powers. Count the pair once if even one of the tests fails. The [repeated-prime argument](dominoes/lucas-corners.md) bounds that count by a constant times $X^{1.7}\log X$. There are about $X^2/(\log X)^2$ ordered pairs. The fraction left over therefore tends to zero. Twin primes are so sparse that this estimate alone could miss every one of them.

**What happens if we pick an index at random?** The [new counting argument](dominoes/pell-tail.md) proposes that the chance of getting a square tends to zero as we choose from larger and larger ranges. There is no restriction on how many primes divide the index. Even an infinite list of exceptions could have this property, just as perfect squares themselves get sparser.

The domino formula needs checks on all the divisors of the width plus one. For example, 35 brings the known exception 7 with it, even though 35 itself passes. The argument shows that very large exceptional divisors are rare too. This leads to a proposed [positive limiting fraction](dominoes/stanley-density.md) of widths where Stanley's polynomial cannot be factored over the rational numbers. Among each 210 consecutive values of the width plus one, 30 are multiples of 7, seven are multiples of 30 and one is both. At most 174 out of 210, or 29 out of 35, remain eligible. Whether the limiting fraction reaches that upper bound is open.

**Can changing the price of a domino remove the surprise?** Give each domino lying within a column a weight of two and each horizontal domino a weight of one. A tiling with three within-column dominoes now contributes eight. At width 13 the usual answer needs 112 earlier counts. With these weights the [new draft](dominoes/local-two.md) gives 128, the full size of the original formula. The same full-size rule holds at every width under its weight condition. A [second calculation](dominoes/local-two-more.md) even lets you give each within-column domino weight $\sqrt 2$. Now each pair contributes two, and the recurrence still has all 128 terms at width 13.

**How do the proofs for five positions work?** Think of a term in the counting formula as a checklist. For [dominoes](dominoes/five-weights.md) at positive rational weights other than one and [rooted forests](dominoes/forest-five.md) at any positive rational weight, the drafts show that two checklists differing in at most five places cannot produce the same growth rate. They allow larger boards. A collision on such a board would have to involve more places.

How did the earlier work handle growing primes? Pick two different primes up to a large cutoff. Ask whether the test can certify **all** widths obtained by raising them to any positive powers, multiplying and subtracting one. The earlier [combined tests](dominoes/combined.md) sort pairs into boxes according to the remainders of both primes on division by 840. Inside each box nine further tests can be combined by multiplication. The proposed upper bound on the fraction left unresolved is below one in a trillion as the cutoff tends to infinity. Each pair counts once, regardless of the number of widths it generates.

The [all-powers argument](dominoes/all-powers.md) takes this further. In the limit the exceptional fraction goes to zero. The trick is that large exponents make a square root so close to a particular noninteger fraction that it cannot be an integer. For 317 and 331 only [three mixed cases](dominoes/all-powers.md#the-key-example) need individual checks. The same strategy works for almost every tuple of any fixed number of primes.

What if we sample **all widths**? The known repetitions cover 21 out of every 210 widths. Any extra repetition would persist on a whole arithmetic progression outside those 21 classes. So [proving that 90% have simple roots](dominoes/inheritance.md) would settle the entire question.

Try a different experiment. List the integers up to a cutoff that have exactly three distinct prime factors. For each integer, subtract one to get a board width. Our proposed theorem says the fraction with simple roots tends to 100% as the cutoff grows. Three can be replaced by any fixed positive count. The trick is to test whether a certain number could be a square. Each new test cuts away at least a third of the remaining residue choices. A genuine square has to pass every test.

[See the diagram](dominoes/one.svg) · [Read the density-one argument](dominoes/one.md) · [See how two tests combine](dominoes/density.md) · [Read the prime factor argument](dominoes/support.md) · [Prime powers](dominoes/README.md) · [See the finite test](dominoes/finite.md)

## 11. Making a polygonal Spectre

**Can the shape of a puzzle edge force matching?** Start with the polygon called Tile(1,1). Color its marked corners alternately red and blue. Give every edge the same small bend, always reading from red to blue.

![A straight edge replaced by a bent path and another copy fitted against it](guide/edge.svg)

If the red endpoints and the first segments match, both tiles arrive at their first bend together. When they turn together too, the entire paths must agree. This can force all pieces to have the same handedness, like using only left gloves. The proof also needs to show that straightening all the paths gives a valid tiling. It builds on the original authors’ aperiodicity theorem.

The initial note treats a restricted set of bend angles. [Exploration 13](#13-the-first-bend) addresses some of the exceptions.

[Read the sufficient condition and its assumptions](plane/spectre.md)

## 12. A ring around a polygon

**How far can you get if you try to tile the plane with a shape that eventually fails?** Surround one tile with copies. A complete first ring, called a *corona*, covers a neighborhood of the central tile on every side and at every corner.

![Two regular heptagon corners leave too little space for a third](guide/corona.svg)

A regular heptagon has angles of about 128.6°. Two leave about 102.9° to reach a full turn. A third will not fit. An irregular heptagon could use a smaller angle there, but the side lengths have to match as well.

Under whole-edge matching at the central corners, the proposed argument rules out even one ring for convex polygons with at least seven sides and at most one repeated pair of lengths. It keeps track of which lengths can meet at a corner and how much angle is still available.

[Read the ring argument](plane/corona.md)

## Six explorations

These are follow-up questions. Each has a concrete result to check and a limit on what it establishes.

### 13. The first bend

![A convex sector and a concave sector meet at a bend and together fill a full turn.](guide/bends.svg)

At a junction of three red corners there are three rays between neighboring tiles. Each tile contributes one inward and one outward bend. Two inward bends would need more than a full turn, so they cannot be paired together. Three inward bends and three pairs force exactly one inward bend per pair. This counting idea handles a 45° turn that the first argument left out.

The follow-up proposes that every single bend strictly between 0° and 90° works for the specified simple, consistently oriented decoration. One special 60° case needs a finite check. More complicated paths still have restrictions.

[Inspect the first-bend test](explorations/spectre.md)

### 14. One and two rings of heptagons

![The two-ring test reduces 615 records to six, then rules out all six by projection.](explorations/second.svg)

Seven sides with exactly five lengths can have one length used three times, or two lengths each used twice. Place those labels around the boundary. After allowing turns, reflections and relabeling, there are 16 different patterns.

The search tries the neighbors across each side and checks whether the corner angles can add up. Each rejected combination comes with integer arithmetic showing why the angles cannot fit. The proposed bound is **at most four distinct side lengths** for a complete edge-to-edge first ring. With four lengths there are 33 patterns. Ten fail the same test.

In the [first-ring chart](explorations/four.svg), AABCABD has a different problem. One corner still has a gap. Matching the side lengths requires at least two more angles, and even two copies of the smallest available angle would take up too much room. That rules out an eleventh pattern. The numbers beside the other 22 patterns bound the smallest angle. Every one needs an angle strictly below 60°. Two of them need a corner of 10° or less. We still have no construction for any of them.

Now surround the first ring with a second one. Every tile touching the center needs its own full ring. Read a shared edge from the other tile and check that it can give the same match. Doing this for all seven edges and checking the angles leaves just one four-length word, AABACCD.

The last six candidates fail a simple walking test. Walk around the heptagon, adding up your progress in the direction of the B side. The B side takes you forward. The A sides together take you forward too, as does D. Even the two C sides together cannot take you back. You cannot finish where you started. This is why two rings would require **at most three distinct lengths**.

Now try three lengths and use each at least twice. There must be three sides of one length and two each of the others. The [pattern sheet](explorations/three.svg) gives twelve ways to arrange them around the rim. When you add a corner to fill a gap, it has to fit in the remaining angle. Its own tile also needs neighbors. Checking these two demands together leaves **AABACCB** and **AABBACC**. The [new walking test](explorations/balanced.md) rules out both. Tilt the drawing so the two C sides rise and fall by equal amounts. The three A sides together climb, while the two B sides together cannot lose height. The last corner would have to finish above the first. This works even for arbitrarily sharp corners.

[Three-length test](explorations/three.md) · [Two rings and the projection proof](explorations/second.md) · [First-ring certificates](explorations/heptagon.md)

### 15. Triangular boards and stones

![The two nine-row solutions are reflections. The highlighted stone touches the left or right end of row three.](guide/stones.svg)

Picture a triangular stack of dots. A stone covers the three nearest dots forming a tiny triangle, either pointing up or pointing down. Color the board so each stone covers one dot of each of three colors.

Pair the first two colors according to each stone. Locally there may be a choice of two dots of the third color. The proposed test joins those alternatives by a line, merging all outside choices into a single exit. If the lines form a connected network without a loop, follow each line toward the exit. Choosing the starting point of each arrow completes the tiling uniquely.

For nine rows there are two solutions, related by reflection. Picking just the left-hand version lets us study half the count. The longer-term question asks whether sufficiently large counts are divisible by every fixed power of two.

[Follow the tree argument](explorations/stones.md)

### 16. Can strips of squares slide?

![Counts of square tilings after omitting one or two sizes from 1 through 8.](explorations/six-squares/comparison.svg)

Use squares of all six side lengths from 1 through 6. Two neighbors cannot share a complete side of both squares. In addition, any two squares of the same size must be interchangeable by a symmetry of the whole tiling.

Imagine sliding one horizontal strip slightly to the right. To preserve the symmetries while allowing arbitrary offsets, separate families of strips would need disjoint sets of sizes. The two candidate sets left by the calculation overlap in 1, 3 and 4. Only the first contains 2 and only the second contains 6. They cannot split the six sizes between them.

This leaves only a half-unit grid to check. In fact every surviving pattern fits on a unit grid. The search finds **31 different tilings** after removing rotated, reflected and shifted copies. In the [six-size atlas](explorations/six-squares/atlas.svg) each color stands for one size. The period area counts the unit cells needed to repeat the pattern across the plane.

What changes if we require size 7 as well? The same method finds **34 tilings**. Adding 8 gives **40 tilings**. Try reading the chart above by leaving out two lengths. Omit 1 and 2 and the only sizes left are 3 through 8. Exactly one tiling remains. The starting point for the general argument is that a tiling with integer sizes that cannot fit on any half-unit grid must have room for strips to move.

Now require **all nine sizes** from 1 through 9. The count falls to [16 tilings](explorations/nine.md). In the [nine-size atlas](explorations/six-squares/nine.svg), try drawing a horizontal or vertical line that avoids every square interior forever. Every route is blocked.

Which sizes allow sliding? Imagine rolling one strip into a cylinder by joining its repeating ends. With sides up to 11 there are [21 possible strip patterns](explorations/six-squares/cylinders.svg) that give continuous motion. They use [13 different sets of sides](explorations/cylinders.md). The sheet shows the repeating patterns flat.

How many strips can move at once? In [this nine-size example](explorations/dimensions.md) you can move the upper and lower strips separately while the middle one stays put. One offset no longer predicts the other. Nine is the proposed minimum for this freedom, and the [extended calculation](explorations/offsets-128.md) gives a minimum through **128 independent offsets**. The trick is to compare widths as fractions of one common period. For example, a square of width 9 in a period of 61 and one of width 27 in a period of 183 would become the very same size. They cannot serve two independently moving strip families.

There is also a [minimum largest square](explorations/offsets.md) for two independent offsets. Keep one strip fixed and slide its two neighbors separately. For this to work the central strip can use each size only once in a period. Look at [eight such strips](explorations/six-squares/levels.svg). Even the smallest needs a square of side **18**. Could you add extra sizes in a different strip? Both strips would have to repeat after the same horizontal distance. Through side 23 this leaves [exactly four sets of sizes](explorations/companions.md). In some examples there is no straight cut where you could unroll the cylinder without slicing a square.

[All 37 size sets](explorations/survey.md) · [Eight-size atlas](explorations/six-squares/eight.svg) · [Seven-size atlas](explorations/six-squares/seven.svg) · [See a sliding example](explorations/sliding.md) · [See the search](explorations/squares.md)

### 17. Counting by rotation

![Two order-two solutions. A dark line joins each straight group of three hexagonal cells.](guide/benzels.svg)

A *benzel* here is a board of hexagonal cells. Each tile is a straight row of three cells. Rotate a solution by 120° and then by another 120°. Either you have produced three different solutions or the first rotation already returned the original one.

All groups of three disappear when you take the remainder after division by three. So it is enough to count solutions fixed by rotation to find that remainder. At order five the program counted **196,711,737,996,092,119** fixed tilings. The remainder is one, so the full count must also leave one. The full count itself remains unknown here.

[See the smaller counts and reproduction instructions](explorations/benzels.md)

### 18. Why 160 pieces is harder than 40

Double the side of the 40-piece board from 40 to 80. Its area quadruples. The same 5–7–8 triangle would now have to fit 160 times. There is more room for seams on opposite sides of a line to break at different places.

![A seam of length 21 divided into three sevens above and a five and two eights below](guide/contacts.svg)

Trace the breaks at 5, 7, 13 and 14. Each is a *split contact*, where an endpoint on one side meets the middle of an edge on the other. The diagram shows the length arithmetic only. The first counting argument forces at least **58** split contacts in a hypothetical 160-piece tiling. Whether such a tiling exists is still unresolved here.

What if there are exactly 58 splits? Look at the row of three sevens above. In the [patch diagram](explorations/patches.svg), each gap between two bottom triangles fits one upside-down triangle. Their tips make a shorter row of two sevens. Repeat once more to get one seven. Counting all such patches accounts for at least 118 tiles. This gave a way to test whether all the patches could fit.

At [59 splits](explorations/fifty-nine.md) the board has no 7s along its boundary. Each side has eight 5s and five 8s. Following the 8s along the boundary rules out one of the three possible ways to assemble the even-parity seams.

The [new search](explorations/seams.md) proposes **at least 62 splits**. Here is the shortcut. With at most 61, certain ways of matching two sides are too costly to use in two different places off the same line. Whenever the program sees the first costly contact, it marks the line through that contact. A second costly contact off the line rules out the whole partial tiling. In one boundary case even a single violation is too costly.

[Read the bound](explorations/contacts.md) · [Why the patches are disjoint](explorations/patches.md)

---

[Back to the illustrated index](README.md) · [Run the checks](README.md#reproduce-the-checks) · [Read the literature notes](LITERATURE.md)
