import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
A direct replacement for the tensor-product invariance argument in §2 of
mixed-digit.md. Ian Doxsee used Astra 6.3 extensively in this research.

Choose a prime p. Take the full mixed difference in all coordinates *except*
p, and allow the remaining pairs of endpoints to vary in a parameter z : X.
In mixedDigit the variables j and J denote these partial differences in ZMod 2.
Use the chart y/x for the chosen coordinate, so (x,y) ↦ (x,y+x) adds one.
The transformations s and w on X shear and interchange the other coordinates.
They operate identically on every corner of a rectangle. The four-term rule
has right hand side J(x+y,y), so its change of parameter q is independent of
the chosen coordinate. Only the period of s and surjectivity of w are used.

The main theorem singleSteps starts with the original pointwise functions
j and J. It assumes the affine product of differences for J vanishes for
one nonzero step per prime at every starting point. The summation rule at
infinity, swap and four-term formulas are hypotheses. It proves that every
full mixed difference of j vanishes. It does not establish the Dedekind
sum identities or the subsequent analytic argument.

Tested with Lean and Mathlib 4.24.0 using lake env lean /path/to/MixedDigit.lean.
-/

namespace FirstPrimes.MixedDigit

abbrev Bit := ZMod 2

variable {p : ℕ} [Fact p.Prime] {X : Type*}

def step : Option (ZMod p) → Option (ZMod p)
  | none => none
  | some x => some (x + 1)

def flipPoint : Option (ZMod p) → Option (ZMod p)
  | none => some 0
  | some x => if x = 0 then none else some x⁻¹

/-- A constant finite row extends as the same constant at infinity. -/
theorem extendConstant (hp : Odd p) (J : Option (ZMod p) → X → Bit)
    (aff : ∀ a b z, J (some a) z = J (some b) z)
    (inf : ∀ z, J none z = ∑ a : ZMod p, J (some a) z) :
    ∀ a b z, J a z = J b z := by
  have h : ∀ a z, J a z = J (some 0) z := by
    rintro (_ | a) z
    · rw [inf, Finset.sum_congr rfl (fun i _ => aff i 0 z),
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      obtain ⟨k,hk⟩ := hp
      have one : (p : Bit) = 1 := by
        rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        rw [show ((↑(2:ℕ)) : Bit) = 0 by decide, zero_mul, zero_add]
      rw [one, one_mul]
    · exact aff _ _ _
  exact fun a b z => (h a z).trans (h b z).symm

/-- After n iterations, the other coordinates are fixed. If p does not
divide n, translation by n has a single orbit on the finite points. -/
theorem orbit (s : X → X) {n : ℕ} (hn : ¬p ∣ n)
    (period : ∀ z, s^[n] z = z)
    (d : ZMod p → X → Bit) (inv : ∀ a z, d (a + 1) (s z) = d a z) :
    ∀ a b z, d a z = d b z := by
  have iter : ∀ (k : ℕ) a z, d (a + k) (s^[k] z) = d a z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a z
      rw [Nat.cast_succ, ← add_assoc, Function.iterate_succ_apply', inv, ih]
  have jump : ∀ (k : ℕ) a z, d (a + k * (n : ZMod p)) z = d a z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a z
      have h := iter n (a + k * (n : ZMod p)) z
      rw [period, ih] at h
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h]
  intro a b z
  have ne : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hn
  have h := jump ((a - b) / (n : ZMod p)).val b z
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ne, add_sub_cancel] at h
  exact h

/-- Shear fixes infinity. Subtracting its value removes the common change.
The swap exchanges zero and infinity while fixing one. -/
theorem rigidity (j : Option (ZMod p) → X → Bit)
    (s w : X → X) {n : ℕ} (hn : ¬p ∣ n)
    (period : ∀ z, s^[n] z = z) (onto : Function.Surjective w)
    (shear : ∀ a b z, j a z + j (step a) (s z) = j b z + j (step b) (s z))
    (swap : ∀ a b z, j a z + j (flipPoint a) (w z) =
      j b z + j (flipPoint b) (w z)) :
    ∀ a b z, j a z = j b z := by
  let d (a : ZMod p) (z : X) := j (some a) z - j none z
  have inv : ∀ a z, d (a + 1) (s z) = d a z := by
    intro a z
    have h := shear (some a) none z
    simp only [step] at h
    dsimp [d]
    rw [sub_eq_iff_eq_add, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    calc
      _ = -j (some a) z + (j (some a) z + j (some (a + 1)) (s z)) := by
        rw [neg_add_cancel_left]
      _ = _ := by rw [h, ZMod.neg_eq_self_mod_two, add_assoc]
  have finite : ∀ a b z, j (some a) z = j (some b) z := by
    intro a b z
    exact sub_left_inj.mp (orbit s hn period d inv a b z)
  have extra : ∀ z, j none z = j (some 1) z := by
    intro z
    obtain ⟨u,rfl⟩ := onto z
    have h := swap (some 0) (some 1) u
    rw [finite 0 1 u] at h
    simpa [flipPoint] using h
  have all : ∀ a z, j a z = j (some 1) z := by
    rintro (_ | a) z
    · exact extra z
    · exact finite _ _ _
  exact fun a b z => (all a z).trans (all b z).symm

/-- Full version using the two identities and the extension at infinity.
The particular parameter maps r and q on the right of the four-term identity
need no properties. In the application n = K/p. -/
theorem mixedDigit (hp : Odd p) (j J : Option (ZMod p) → X → Bit)
    (s w q : X → X) (r : Option (ZMod p) → Option (ZMod p))
    {n : ℕ} (hn : ¬p ∣ n) (period : ∀ z, s^[n] z = z)
    (onto : Function.Surjective w)
    (aff : ∀ a b z, J (some a) z = J (some b) z)
    (inf : ∀ z, J none z = ∑ a : ZMod p, J (some a) z)
    (swap : ∀ a z, j a z + j (flipPoint a) (w z) = J a z)
    (four : ∀ a z, j a z + j (step a) (s z) = J (r a) (q z)) :
    ∀ a b z, j a z = j b z := by
  have constant := extendConstant hp J aff inf
  apply rigidity j s w hn period onto
  · intro a b z
    rw [four, four, constant (r a) (r b)]
  · intro a b z
    rw [swap, swap, constant a b]

/-! Realize those partial differences on an arbitrary finite product. -/

variable {I : Type} [Fintype I] [DecidableEq I]
  {P : I → ℕ} [∀ i, Fact (P i).Prime]

abbrev Point (P : I → ℕ) := ∀ i, Option (ZMod (P i))
abbrev Box (P : I → ℕ) := ∀ i, Bool → Option (ZMod (P i))

def corner (b : Box P) (v : I → Bool) : Point P := fun i => b i (v i)

def partialSum (f : Point P → Bit) (b : Box P) : Bit :=
  ∑ v : I → Bool, f (corner b v)

def move (u : ∀ i, Option (ZMod (P i)) → Option (ZMod (P i)))
    (b : Box P) : Box P := fun i e => u i (b i e)

/-- Replace an infinite endpoint in the i-th coordinate by a finite one. -/
def fill (b : Box P) (i : I) (x : ZMod (P i)) : Box P :=
  Function.update b i (fun e => some ((b i e).getD x))

omit [Fintype I] [∀ i, Fact (P i).Prime] in
theorem corner_fill (b : Box P) (i : I) (x : ZMod (P i)) (v : I → Bool) :
    corner (fill b i x) v =
      Function.update (corner b v) i (some (((corner b v) i).getD x)) := by
  funext k
  by_cases h : k = i
  · subst k; simp [corner, fill]
  · simp [corner, fill, h]

/-- The infinity rule still holds at a corner with finite i-th coordinate,
where all P i summands coincide and P i is odd. -/
theorem fillSum (odd : ∀ i, Odd (P i)) (f : Point P → Bit)
    (rule : ∀ (y : Point P) i, y i = none →
      f y = ∑ x : ZMod (P i), f (Function.update y i (some x)))
    (b : Box P) (i : I) :
    partialSum f b = ∑ x : ZMod (P i), partialSum f (fill b i x) := by
  unfold partialSum
  rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod (P i))))]
  apply Finset.sum_congr rfl
  intro v _
  simp only [corner_fill]
  generalize corner b v = y
  cases h : y i with
  | none => simpa only [Option.getD_none] using rule y i h
  | some a =>
    simp only [Option.getD_some]
    simp only [← h, Function.update_eq_self,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    obtain ⟨k,hk⟩ := odd i
    have one : (↑(P i) : Bit) = 1 := by
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        show ((↑(2:ℕ)) : Bit) = 0 by decide, zero_mul, zero_add]
    rw [one, one_mul]

/-- Extend equality of mixed sums from all affine boxes to all projective
boxes, by inserting finite points in a single coordinate at each step. -/
theorem affineExtension (odd : ∀ i, Odd (P i)) (f g : Point P → Bit)
    (rf : ∀ (y : Point P) i, y i = none →
      f y = ∑ x : ZMod (P i), f (Function.update y i (some x)))
    (rg : ∀ (y : Point P) i, y i = none →
      g y = ∑ x : ZMod (P i), g (Function.update y i (some x)))
    (aff : ∀ b : Box P, (∀ i e, b i e ≠ none) → partialSum f b = partialSum g b)
    (b : Box P) : partialSum f b = partialSum g b := by
  suffices aux : ∀ S : Finset I, ∀ c : Box P,
      (∀ i, i ∉ S → ∀ e, c i e ≠ none) → partialSum f c = partialSum g c by
    exact aux Finset.univ b (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro c hc
    exact aff c (fun i => hc i (by simp))
  | @insert i S _ ih =>
    intro c hc
    rw [fillSum odd f rf c i, fillSum odd g rg c i]
    apply Finset.sum_congr rfl
    intro x _
    apply ih
    intro k hk e
    by_cases h : k = i
    · subst k; simp [fill]
    · simpa [fill,h] using hc k (by simp [h,hk]) e

omit [Fintype I] [DecidableEq I] in
theorem stepPeriod {n : ℕ} (hn : ∀ i, P i ∣ n) (b : Box P) :
    (move (P := P) (fun _ => step))^[n] b = b := by
  funext i e
  have h : ∀ k : ℕ, ((move (P := P) (fun _ => step))^[k] b) i e =
      (b i e).map (fun a : ZMod (P i) => a + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change step _ = _
      rw [ih]
      cases b i e <;> simp [step,add_assoc]
  rw [h, (ZMod.natCast_eq_zero_iff _ _).mpr (hn i)]
  simp

omit [Fintype I] [DecidableEq I] in
theorem flipSurj :
    Function.Surjective (move (P := P) (fun _ => flipPoint)) := by
  intro b
  refine ⟨move (fun _ => flipPoint) b, ?_⟩
  funext i e
  change flipPoint (flipPoint (b i e)) = b i e
  cases b i e with
  | none => simp [flipPoint]
  | some a =>
    by_cases h : a = 0
    · simp [flipPoint,h]
    · simp [flipPoint,h]

/-- In the chart y/x the change (x,y) ↦ (x+y,y) is conjugate to the
translation (x,y) ↦ (x,y+x) via interchange. -/
def otherStep (a : Option (ZMod p)) := flipPoint (step (flipPoint a))

/-- Projective mixed-difference theorem, with one distinguished prime p
and an arbitrary finite family of other primes P i. The input is a vanishing
affine mixed difference of J, the coordinate summation rules at infinity,
and the two pointwise relations between j and J. The output says that for
any projective box the two opposite p-faces have equal sums of j. Equivalently,
their sum (the full mixed difference) vanishes modulo two.

The integer n can be the product of all primes other than p. -/
theorem projectiveMixed (hp : Odd p) (odd : ∀ i, Odd (P i))
    {n : ℕ} (hn : ¬p ∣ n) (hm : ∀ i, P i ∣ n)
    (j J : Option (ZMod p) → Point P → Bit)
    (aff : ∀ a b (c : Box P), (∀ i e, c i e ≠ none) →
      partialSum (J (some a)) c = partialSum (J (some b)) c)
    (inf : ∀ y, J none y = ∑ a : ZMod p, J (some a) y)
    (rest : ∀ a (y : Point P) i, y i = none →
      J a y = ∑ x : ZMod (P i), J a (Function.update y i (some x)))
    (swap : ∀ a y, j a y + j (flipPoint a) (fun i => flipPoint (y i)) = J a y)
    (four : ∀ a y, j a y + j (step a) (fun i => step (y i)) =
      J (otherStep a) (fun i => otherStep (y i))) :
    ∀ a b (c : Box P), partialSum (j a) c = partialSum (j b) c := by
  apply mixedDigit hp (fun a => partialSum (j a)) (fun a => partialSum (J a))
    (move (fun _ => step)) (move (fun _ => flipPoint)) (move (fun _ => otherStep))
    otherStep hn (stepPeriod hm) flipSurj
  · intro a b
    exact affineExtension odd _ _ (rest _) (rest _) (aff a b)
  · intro c
    unfold partialSum
    simp only [inf]
    rw [Finset.sum_comm]
  · intro a c
    unfold partialSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => swap a (corner c v))
  · intro a c
    unfold partialSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => four a (corner c v))

/-! From one nonzero additive step in each coordinate to arbitrary endpoints. -/

omit [Fintype I] in
theorem translation {d : ZMod p} (hd : d ≠ 0) (H : ZMod p → Bit)
    (inv : ∀ a, H a = H (a + d)) : ∀ a b, H a = H b := by
  have h : ∀ k : ℕ, H (↑k * d) = H 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← inv, ih]
  have u : ∀ a, H a = H 0 := by
    intro a
    simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd] using h (a / d).val
  exact fun a b => (u a).trans (u b).symm

omit [∀ i, Fact (P i).Prime] in
theorem splitBox (F : Point P → Bit) (c : Box P) (i : I) :
    ∃ H : Option (ZMod (P i)) → Bit, ∀ a,
      partialSum F (Function.update c i a) = H (a false) + H (a true) := by
  let toggle (v : I → Bool) := Function.update v i (!(v i))
  have inv : Function.Involutive toggle := by
    intro v
    funext k
    by_cases hk : k = i
    · subst k; simp [toggle]
    · simp [toggle,hk]
  let val (x : Option (ZMod (P i))) (v : I → Bool) :=
    F (corner (Function.update c i (fun _ => x)) v)
  let H (e : Bool) (x : Option (ZMod (P i))) :=
    ∑ v : I → Bool, if v i = e then val x v else 0
  have eq : ∀ x, H true x = H false x := by
    intro x
    apply Fintype.sum_bijective toggle inv.bijective
    intro v
    have same : val x v = val x (toggle v) := by
      apply congrArg F
      funext k
      by_cases hk : k = i
      · subst k; simp [corner]
      · simp [corner,toggle,hk]
    rw [same]
    simp [toggle]
  refine ⟨H false, ?_⟩
  intro a
  rw [← eq (a true)]
  unfold H partialSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have same : F (corner (Function.update c i a) v) = val (a (v i)) v := by
    apply congrArg F
    funext k
    by_cases hk : k = i
    · subst k; simp [corner]
    · simp [corner,hk]
  rw [same]
  cases h : v i <;> simp

def Adj (d : ∀ i, ZMod (P i)) (b : Box P) (i : I) : Prop :=
  ∃ x : ZMod (P i), b i false = some x ∧ b i true = some (x + d i)

theorem bitCancel (a b : Bit) : a + b = 0 ↔ a = b := by
  rw [← ZMod.neg_eq_self_mod_two b, ← sub_eq_add_neg, sub_eq_zero, ZMod.neg_eq_self_mod_two]

theorem stepExtension (d : ∀ i, ZMod (P i)) (hd : ∀ i, d i ≠ 0)
    (F : Point P → Bit)
    (van : ∀ b : Box P, (∀ i, Adj d b i) → partialSum F b = 0)
    (b : Box P) (hb : ∀ i e, b i e ≠ none) : partialSum F b = 0 := by
  suffices aux : ∀ S : Finset I, ∀ c : Box P, (∀ i e, c i e ≠ none) →
      (∀ i, i ∉ S → Adj d c i) → partialSum F c = 0 by
    exact aux Finset.univ b hb (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro c _ hc
    exact van c (fun i => hc i (by simp))
  | @insert i S _ ih =>
    intro c finite hc
    obtain ⟨H,split⟩ := splitBox F c i
    have inv : ∀ x, H (some x) = H (some (x + d i)) := by
      intro x
      let a (e : Bool) := some (if e then x + d i else x)
      have zero : partialSum F (Function.update c i a) = 0 := by
        apply ih
        · intro k e
          by_cases h : k = i
          · subst k; simp [a]
          · simpa [h] using finite k e
        · intro k hk
          by_cases h : k = i
          · subst k; exact ⟨x, by simp [a], by simp [a]⟩
          · simpa [Adj,h] using hc k (by simp [h,hk])
      rw [split, bitCancel] at zero
      simpa [a] using zero
    have h := split (c i)
    rw [Function.update_eq_self] at h
    rw [h, bitCancel]
    cases hf : c i false with
    | none => exact (finite i false hf).elim
    | some x =>
      cases ht : c i true with
      | none => exact (finite i true ht).elim
      | some y =>
        exact translation (hd i) (fun u => H (some u)) inv x y

/-- Main result of this file. For each prime the affine box has a single
prescribed nonzero step, as in the additive difference product in (1).
Every base point is allowed. From vanishing on these boxes, together with
the projective identities, deduce vanishing for j on every projective box.
The two displayed sums correspond to the two faces in the p coordinate. -/
theorem singleSteps (hp : Odd p) (odd : ∀ i, Odd (P i))
    (distinct : ∀ i, P i ≠ p)
    (d₀ : ZMod p) (hd₀ : d₀ ≠ 0) (d : ∀ i, ZMod (P i)) (hd : ∀ i, d i ≠ 0)
    (j J : Option (ZMod p) → Point P → Bit)
    (van : ∀ x (c : Box P), (∀ i, Adj d c i) →
      partialSum (J (some x)) c + partialSum (J (some (x + d₀))) c = 0)
    (inf : ∀ y, J none y = ∑ a : ZMod p, J (some a) y)
    (rest : ∀ a (y : Point P) i, y i = none →
      J a y = ∑ x : ZMod (P i), J a (Function.update y i (some x)))
    (swap : ∀ a y, j a y + j (flipPoint a) (fun i => flipPoint (y i)) = J a y)
    (four : ∀ a y, j a y + j (step a) (fun i => step (y i)) =
      J (otherStep a) (fun i => otherStep (y i))) :
    ∀ a b (c : Box P), partialSum (j a) c + partialSum (j b) c = 0 := by
  have prime : p.Prime := Fact.out
  have avoid : ∀ S : Finset I, ¬p ∣ ∏ i ∈ S, P i := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using prime.not_dvd_one
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi]
      intro dvd
      rcases prime.dvd_mul.mp dvd with h | h
      · have pi : (P i).Prime := Fact.out
        exact distinct i ((pi.dvd_iff_eq prime.ne_one).mp h)
      · exact ih h
  have aff : ∀ a b (c : Box P), (∀ i e, c i e ≠ none) →
      partialSum (J (some a)) c = partialSum (J (some b)) c := by
    intro a b c hc
    apply translation hd₀ (fun x => partialSum (J (some x)) c) _ a b
    intro x
    apply (bitCancel _ _).mp
    let F (y : Point P) := J (some x) y + J (some (x + d₀)) y
    have eq : ∀ b : Box P, partialSum F b =
        partialSum (J (some x)) b + partialSum (J (some (x + d₀))) b := by
      intro b
      exact Finset.sum_add_distrib
    rw [← eq]
    apply stepExtension d hd F _ c hc
    intro b hb
    exact (eq b).trans (van x b hb)
  intro a b c
  apply (bitCancel _ _).mpr
  exact projectiveMixed hp odd (avoid Finset.univ)
    (fun i => Finset.dvd_prod_of_mem P (Finset.mem_univ i)) j J aff inf rest swap four a b c

#print axioms singleSteps
end FirstPrimes.MixedDigit
