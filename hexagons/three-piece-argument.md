# A proposed proof of the three-piece hexagon formula

The problem is Conjecture 6.3 in [Érika Roldán, *The Sophie Taeuber-Arp Problem*, v1](https://arxiv.org/abs/2612.12915v1). This note builds on that paper's Theorem 1, Lemmas 2.2, 4.5 and 6.4, and Propositions 4.6, 5.1 and 5.3. Earlier solutions include [Ho Kim's Lean project](https://github.com/skyho0526/hexagon-three-polyiamonds) and [a short proof in the Sniper project](https://github.com/FlareZ123/sniper/blob/main/problems/sophie-taeuber-arp-perfect-partitions/im-results/agent11-three-piece-conjecture63.md). This is a comparison proof and independent geometric check.

## Statement

Partition a regular triangular-lattice hexagon of integer side n ≥ 2 into three pairwise noncongruent convex unions of unit triangles. Area is measured in unit triangles. Write D₃(n) for the smallest difference between largest and smallest area. The total is 6n², so each piece's **deviation** is its area minus 2n².

Put r = √3 n and X = {⌊r⌋, ⌈r⌉} ∩ (n, 2n). For each x in X set

    m = x − n,   h = 2n − x,   e = x² − 3n²,
    g = (3n − x) dist(m, 4ℤ),
    T(x) = max{g, (3|e| + g)/2}.

If X has two elements x and y, put I(x,y) equal to the range of the three numbers x² − n², y² − n², 8n² − x² − y².

**Claim.** D₃(n) is the minimum of the one or two T values and, when defined, I.

## 1. The T candidates really are admissible

Use axial coordinates (u,v) on unit vectors at 60°. The board is |u|, |v|, |u+v| ≤ n. For any integer n < x < 2n cut off the cap v ≥ h, then split the remainder by u = w, with w a nearest integer to m/4. We have 0 ≤ w < m, so the junction lies strictly inside the first cut.

The cap has area x² − n². For the other pieces, the absolute area difference is (3n − x)|m − 4w| = g. Their deviations thus equal (−e ± g)/2. By Roldán's Lemma 6.4 this achieves the smallest possible range for a T cut with this cap, even allowing congruence. It remains to check noncongruence.

* The cap is a trapezoid with sides n, m, x, m.
* The right piece has vertices (w,−n), (n,−n), (n,0), (m,h), (w,h). Its five sides have lengths n−w, n, h, m−w, n+h. Exactly one exceeds n.
* If w > 0 the left piece has vertices (w,h), (w,−n), (0,−n), (−n,0), (−n,h). Two of its five sides, n+h and n+w, exceed n. It differs from both other pieces.
* If w = 0 the repeated vertex disappears. The left quadrilateral has side lengths n+h, n, h, n. Two sides equal n, whereas only one cap side equals n.

Thus every proposed T value is attained. For two distinct x,y in X the parallel cuts in Proposition 5.3 attain I, with two trapezoids of different areas and a hexagon.

## 2. A single feasible cut excludes all distant chords

In any triple of deviations summing to zero, a deviation of absolute value M forces range at least 3M/2. One of the other two must reach at least M/2 in the opposite direction.

Let t be the integer nearest r. For n ≥ 2, n < t < 2n and t ≥ 3n/2. The latter follows by rounding for n = 2 and from r − 1/2 ≥ 3n/2 for n ≥ 3. Hence

    |t² − 3n²| ≤ √3 n + 1/4 < 2n,
    (3n − t) dist(t−n,4ℤ) ≤ 3n,
    D₃(n) ≤ T(t) < 9n/2.

For n ≥ 3, a cap spanning at least n lattice strips has deviation at least n² by Proposition 5.1, forcing range at least 3n²/2 ≥ 9n/2. A smaller cap has m strips and chord length x = n+m. If x is outside X, then |x−r| > 1. Consequently

    |x² − 3n²| > 2√3 n − 1 > 3n  for n ≥ 3.

Again its range exceeds 9n/2. At n = 2, T(3) = 6. A cap of at least two strips already forces range ≥ 6, and 3 is the only smaller cap's chord length. Ties here need no exclusion.

## 3. Exhaust the possible partitions

By Theorem 1 every partition has a Y junction or consists of two successive straight cuts. An admissible Y has range at least 12n−5, or does not exist for n = 2. Thus it cannot improve the candidates.

In a T partition the first cut leaves a whole cap. To improve the formula that cap would need length in X by Step 2, and Lemma 6.4 then gives the corresponding T lower bound. If both cuts are full chords, the two outer pieces are caps. To improve the formula both lengths would need to be in X. Equal lengths would give congruent small caps by hexagon symmetry. Distinct lengths force exactly the three areas defining I. This proves the claimed minimum subject to the cited results.

## Independent numerical check

The accompanying Python file uses only Theorem 1's structural split. It clips the hexagon by every relevant pair of lattice cuts and every interior Y junction, includes both Y orientations, measures the polygons by determinants, and checks congruence using lattice isometries and translation. Run `python check_hexagons.py 100`. The columns give n, the enumerated minimum and the formula. This checks small cases and implementation details. The proof for all n is the argument above.
