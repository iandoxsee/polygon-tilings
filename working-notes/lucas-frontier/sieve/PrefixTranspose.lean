import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Count (a,b) with x*a=b in two orders, then transfer a period.
The interval application uses the multiplicative group modulo sign. -/
namespace FirstPrimes.PrefixTranspose
open Finset
variable {G : Type*} [CommGroup G] [DecidableEq G]

def total (A : Finset G) (J : G → ZMod 2) (x : G) : ZMod 2 :=
  ∑ a ∈ A, J (x * a)

theorem double_count (A B : Finset G) (x : G) :
    (∑ a ∈ A, if x * a ∈ B then (1 : ZMod 2) else 0) =
    (∑ b ∈ B, if x⁻¹ * b ∈ A then (1 : ZMod 2) else 0) := by
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, if b = x * a then (1 : ZMod 2) else 0 := by simp
    _ = ∑ b ∈ B, ∑ a ∈ A, if b = x * a then (1 : ZMod 2) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro b _
      simp_rw [← inv_mul_eq_iff_eq_mul, eq_comm (a := x⁻¹ * b)]
      simp

/-- The integer cutoffs on either side of a complete residue interval.
Use positive residues x and y for a unit and its double. -/
def middle (p x : ℕ) : ZMod 2 :=
  if p < 3*x ∧ 3*x < 2*p then 1 else 0

theorem interval_bits (p x y : ℕ) (hp : p % 6 = 1 ∨ p % 6 = 5)
    (hx : 0 < x) (hu : x < p) (hy : y = (2*x) % p) :
    (if 3*x < p ∨ 2*p < 3*x then (1 : ZMod 2) else 0) = 1 + middle p x ∧
    (if 6*x < p ∨ 5*p < 6*x then (1 : ZMod 2) else 0) =
        1 + middle p x + middle p y := by
  have fold : y = 2*x ∧ 2*x < p ∨ y + p = 2*x ∧ p ≤ 2*x := by
    by_cases h : 2*x < p
    · exact Or.inl ⟨hy.trans (Nat.mod_eq_of_lt h), h⟩
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2*x), Nat.mod_eq_of_lt (by omega : 2*x-p < p)] at hy
      omega
  unfold middle
  constructor <;> split_ifs <;> first | decide | omega

variable (A B : Finset G) (J : G → ZMod 2) (d : G)
    (hA : ∀ x : G, (if x ∈ A then (1 : ZMod 2) else 0) = 1 + J x)
    (hB : ∀ x : G, (if x ∈ B then (1 : ZMod 2) else 0) = 1 + J x + J (d * x))
include hA hB

theorem transpose (x : G) :
    A.card + (total A J x + total A J (d * x)) =
      (B.card : ZMod 2) + total B J x⁻¹ := by
  have h := double_count A B x
  simp_rw [hB, hA, ← mul_assoc, sum_add_distrib] at h
  simpa [total, add_assoc] using h

theorem period_transfer (period : ∀ x, total A J (d^2 * x) = total A J x) :
    ∀ y, total B J (d * y) = total B J y := by
  intro y
  have all : ∀ z, total B J (z * d⁻¹) = total B J z := by
    intro z
    have hz := period z⁻¹
    rw [pow_two, mul_assoc] at hz
    have ht := transpose A B J d hA hB (d * z⁻¹)
    rw [hz, add_comm (total A J (d * z⁻¹)), transpose A B J d hA hB, mul_inv_rev, inv_inv] at ht
    exact (add_left_cancel ht).symm
  simpa [mul_comm d y] using (all (d*y)).symm

omit hA hB in
/-- Only the doubling law modulo sign and a smaller-prefix nonperiod
are required. No primality or generator assumptions enter the transfer. -/
theorem fourth_nonperiod [Fintype G] (p : ℕ) (hp : p % 6 = 1 ∨ p % 6 = 5)
    (r : G → ℕ) (hr : ∀ x, 0 < r x ∧ r x < p)
    (twice : ∀ x, r (d * x) = 2*r x % p ∨ r (d * x) + 2*r x % p = p)
    (sep : ∃ y, total (univ.filter fun i => 6*r i < p ∨ 5*p < 6*r i)
        (fun i => middle p (r i)) (d*y) ≠
      total (univ.filter fun i => 6*r i < p ∨ 5*p < 6*r i)
        (fun i => middle p (r i)) y) :
    ¬ ∀ x, total (univ.filter fun i => 3*r i < p ∨ 2*p < 3*r i)
        (fun i => middle p (r i)) (d^2*x) =
      total (univ.filter fun i => 3*r i < p ∨ 2*p < 3*r i)
        (fun i => middle p (r i)) x := by
  intro bad
  let U := univ.filter fun i => 3*r i < p ∨ 2*p < 3*r i
  let T := univ.filter fun i => 6*r i < p ∨ 5*p < 6*r i
  let f := fun i => middle p (r i)
  have h (x : G) := interval_bits p (r x) (2*r x % p) hp (hr x).1 (hr x).2 rfl
  have ha (x : G) : (if x ∈ U then (1 : ZMod 2) else 0) = 1 + f x := by
    simpa [U, f] using (h x).1
  have hb (x : G) : (if x ∈ T then (1 : ZMod 2) else 0) = 1 + f x + f (d*x) := by
    have fold : middle p (r (d*x)) = middle p (2*r x % p) := by
      have hh := twice x
      unfold middle
      split_ifs <;> first | rfl | omega
    simpa [T, f, fold] using (h x).2
  obtain ⟨y,hy⟩ := sep
  exact hy (period_transfer U T f d ha hb bad y)

end FirstPrimes.PrefixTranspose
#print axioms FirstPrimes.PrefixTranspose.double_count
#print axioms FirstPrimes.PrefixTranspose.transpose
#print axioms FirstPrimes.PrefixTranspose.period_transfer
#print axioms FirstPrimes.PrefixTranspose.interval_bits
#print axioms FirstPrimes.PrefixTranspose.fourth_nonperiod
