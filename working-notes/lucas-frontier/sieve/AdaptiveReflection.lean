import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Tactic.Ring

/-! Reflection of the two overlap sums. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.AdaptiveReflection
open Finset

variable {A : Type} [AddCommGroup A] (L : ℤ → A)

/-- Sum a lower argument and its reflected upper argument.
The second argument is 1 - 2(2m+1-y), including the carry. -/
def row (m : ℕ) (k : ℤ) (y : ℕ) : A :=
  L (k*y) + L (k*(2*(m:ℤ)+1-y)+1)

theorem reflected (q : ℤ) (m : ℕ) (hd : q ∣ 4*(m:ℤ)+1)
    (he : ∀ x, L (-x) = L x) (hp : ∀ x z, L (x+z*q) = L x)
    (two : ∀ a : A, a+a=0) (y : ℕ) :
    row L m (-2) y = 0 := by
  obtain ⟨z,hz⟩ := hd
  unfold row
  have h : -2*(2*(m:ℤ)+1-y)+1 = 2*(y:ℤ)+(-z)*q := by
    rw [neg_mul z q, mul_comm z q, ← hz]
    ring
  rw [h, hp, neg_mul, he, two]

/-- The two omitted classes of nonunits in a reflected pair are handled
separately. Each term is omitted only when its own argument is unchanged. -/
def filtered (q : ℤ) (m : ℕ) (k : ℤ) (y : ℕ) : A :=
  (if q ∣ (y:ℤ) then 0 else L (k*y)) +
  (if q ∣ 2*(m:ℤ)+1-y then 0 else L (k*(2*(m:ℤ)+1-y)+1))

theorem restore (q : ℤ) (hp : ∀ x z, L (x+z*q) = L x)
    (m y : ℕ) (k : ℤ) :
    filtered L q m k y - filtered L q m 0 y = row L m k y - row L m 0 y := by
  have aux (x b : ℤ) :
      (if q ∣ x then 0 else L (k*x+b)) - (if q ∣ x then 0 else L (0*x+b)) =
      L (k*x+b) - L (0*x+b) := by
    split
    · rename_i h
      obtain ⟨z,rfl⟩ := h
      rw [show k*(q*z)+b = b+(k*z)*q by ring, hp, zero_mul, zero_add, sub_self, sub_self]
    · rfl
  unfold filtered row
  rw [add_sub_add_comm, add_sub_add_comm (L _) (L _), aux, show
    (if q ∣ (y:ℤ) then 0 else L (k*y)) - (if q ∣ (y:ℤ) then 0 else L (0*y)) =
    L (k*y) - L (0*y) by simpa only [add_zero] using aux y 0]

theorem overlap (q : ℤ) (m : ℕ) (hd : q ∣ 4*(m:ℤ)+1) (hm : Even m)
    (he : ∀ x, L (-x) = L x) (hp : ∀ x z, L (x+z*q) = L x)
    (two : ∀ a : A, a+a=0) :
    ∑ i ∈ range m, filtered L q m (-2) (i+1) =
    ∑ i ∈ range m, filtered L q m 0 (i+1) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp_rw [restore L q hp, reflected L q m hd he hp two]
  simp only [row, zero_mul, zero_add, zero_sub, sum_const, card_range]
  obtain ⟨u, hu⟩ := hm
  rw [hu, add_nsmul, two]

end FirstPrimes.AdaptiveReflection
