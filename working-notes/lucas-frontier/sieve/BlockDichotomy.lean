import Mathlib.NumberTheory.ArithmeticFunction

/-! The square test after grouping conjugates. Arithmetic inputs are explicit.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.BlockDichotomy
open Finset
variable {I G : Type*} [CommGroup G] {x : I → G}

/-- A parity test that is odd at a unique factor. -/
structure Detector (x : I → G) (i : I) where
  bit : G → ℕ
  zero : bit 1 = 0
  mul : ∀ a b, bit (a*b) = (bit a + bit b) % 2
  hit : bit (x i) = 1
  miss : ∀ j, j ≠ i → bit (x j) = 0

variable {i : I}

theorem Detector.evenSquare (v : Detector x i) (y : G) :
    v.bit (y*y) = 0 := by
  rw [v.mul]
  omega

theorem Detector.outside (v : Detector x i) (S : Finset I) (h : i ∉ S) :
    v.bit (∏ j ∈ S, x j) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [v.zero]
  | @insert j S hn ih =>
    simp only [mem_insert, not_or] at h
    rw [prod_insert hn, v.mul, v.miss j (Ne.symm h.1), ih h.2]

theorem Detector.inside (v : Detector x i) (S : Finset I) (h : i ∈ S) :
    v.bit (∏ j ∈ S, x j) = 1 := by
  classical
  rw [← mul_prod_erase S x h, v.mul, v.hit,
      v.outside _ (notMem_erase i S)]

theorem Detector.obstructs (v : Detector x i) (S : Finset I) (h : i ∈ S) :
    ¬ IsSquare (∏ j ∈ S, x j) := by
  rintro ⟨y,hy⟩
  have e := v.inside S h
  rw [hy, v.evenSquare] at e
  contradiction

theorem productSquare {S : Finset I} (h : ∀ j ∈ S, IsSquare (x j)) :
    IsSquare (∏ j ∈ S, x j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert j S hn ih =>
    obtain ⟨a,ha⟩ := h j (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih (fun k hk => h k (mem_insert_of_mem hk))
    exact ⟨a*b, by rw [prod_insert hn,ha,hb]; ac_rfl⟩

/-- No relation on a nonempty subcollection can survive the detectors. -/
theorem exactTest (W : Prop) (yes : W → ∀ j, Nonempty (Detector x j))
    (no : ¬W → ∀ j, IsSquare (x j)) (S : Finset I) (h : S.Nonempty) :
    IsSquare (∏ j ∈ S, x j) ↔ ¬W := by
  constructor
  · intro sq w
    obtain ⟨j,hj⟩ := h
    obtain ⟨v⟩ := yes w j
    exact v.obstructs S hj sq
  · intro neg
    exact productSquare fun j _ => no neg j

/-- Detectors pass through *every* disjoint grouping of the factors. -/
def grouped {J : Type*} (blocks : J → Finset I)
    (hd : ∀ a b, a ≠ b → Disjoint (blocks a) (blocks b))
    {j : J} (hi : i ∈ blocks j) (v : Detector x i) :
    Detector (fun a => ∏ k ∈ blocks a, x k) j where
  bit := v.bit
  zero := v.zero
  mul := v.mul
  hit := v.inside _ hi
  miss b h := v.outside _ (fun hb => Finset.disjoint_left.mp (hd b j h) hb hi)

#print axioms Detector.evenSquare
#print axioms Detector.outside
#print axioms Detector.inside
#print axioms Detector.obstructs
#print axioms productSquare
#print axioms exactTest
#print axioms grouped
/-- The local detector is the parity of any additive valuation on units. -/
def fromValuation (v : G → ℤ)
    (add : ∀ a b, v (a*b) = v a + v b)
    (odd : v (x i) % 2 = 1) (even : ∀ j, j ≠ i → v (x j) % 2 = 0) :
    Detector x i where
  bit a := (v a % 2).toNat
  zero := by
    have h := add 1 1
    rw [one_mul] at h
    omega
  mul a b := by rw [add]; omega
  hit := by rw [odd]; rfl
  miss j hj := by rw [even j hj]; rfl

/-- The two possible branches can be tested without constructing a field.
The first index ranges over places away from the exceptional set. -/
theorem valuationTest {L : Type*} (v : L → G → ℤ)
    (add : ∀ l a b, v l (a*b) = v l a + v l b)
    (W : Prop)
    (yes : W → ∀ j, ∃ l, v l (x j) % 2 = 1 ∧ ∀ k, k ≠ j → v l (x k) = 0)
    (no : ¬W → ∀ l j, v l (x j) % 2 = 0)
    (S : Finset I) (h : S.Nonempty) :
    (∀ l, v l (∏ j ∈ S, x j) % 2 = 0) ↔ ¬W := by
  classical
  have sumv (l : L) (T : Finset I) : v l (∏ j ∈ T, x j) = ∑ j ∈ T, v l (x j) := by
    induction T using Finset.induction_on with
    | empty =>
      have hh := add l 1 1
      rw [one_mul] at hh
      rw [prod_empty, sum_empty]
      omega
    | @insert j T hn ih => rw [prod_insert hn, sum_insert hn, add, ih]
  constructor
  · intro hv w
    obtain ⟨j,hj⟩ := h
    obtain ⟨l,ho,he⟩ := yes w j
    specialize hv l
    rw [sumv, sum_eq_single_of_mem j hj (fun k _ e => he k e)] at hv
    omega
  · intro nw l
    rw [sumv]
    clear h
    induction S using Finset.induction_on with
    | empty => rw [sum_empty]; rfl
    | @insert j S hn ih =>
      rw [sum_insert hn]
      have := no nw l j
      omega

#print axioms fromValuation
#print axioms valuationTest
end FirstPrimes.BlockDichotomy
