import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-! Sparse polynomials at nonzero points in positive characteristic.

The number of occupied exponent classes modulo ℓ is strictly greater
than the multiplicity modulo ℓ. Indeed X d/dX − a removes an entire
class, while lowering multiplicity by one whenever ℓ does not divide it.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.SparseMultiplicity
open Polynomial Finset

variable {K : Type*} [Field K] {T Q : K[X]} {x : K}

/-- Euler differentiation shifted to kill the class of a. -/
noncomputable def lower (a : ℕ) (T : K[X]) := X * derivative T - C (a:K) * T

theorem coeff_lower (a i : ℕ) (T : K[X]) :
    (lower a T).coeff i = ((i:K) - (a:K)) * T.coeff i := by
  unfold lower
  rw [coeff_sub,coeff_C_mul]
  cases i with
  | zero => rw [coeff_X_mul_zero,Nat.cast_zero]; ring
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]; ring

/-- The surviving factor at x is x times the old leading Taylor
coefficient times the old multiplicity. -/
theorem drop_one (hx : x ≠ 0) (ht : T ≠ 0) {m : ℕ}
    (mult : T.rootMultiplicity x = m+1) (nz : ((m+1:ℕ):K) ≠ 0) (a : ℕ) :
    lower a T ≠ 0 ∧ (lower a T).rootMultiplicity x = m := by
  obtain ⟨H,he,hd⟩ := T.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ht x
  rw [mult] at he
  rw [dvd_iff_isRoot,IsRoot.def] at hd
  let V := X * C ((m+1:ℕ):K) * H + (X - C x) * lower a H
  have ev : V.eval x ≠ 0 := by
    simp only [V,eval_add,eval_mul,eval_X,eval_C,eval_sub,sub_self,zero_mul,add_zero]
    exact mul_ne_zero (mul_ne_zero hx nz) hd
  have hv : V ≠ 0 := by
    intro h
    exact ev (by rw [h,eval_zero])
  have eq : lower a T = V * (X - C x)^m := by
    unfold V lower
    rw [he,derivative_mul,derivative_pow_succ,derivative_X_sub_C,Nat.cast_add,Nat.cast_one]
    ring
  rw [eq,rootMultiplicity_mul_X_sub_C_pow hv,rootMultiplicity_eq_zero ev,zero_add]
  exact ⟨mul_ne_zero hv (pow_ne_zero _ (X_sub_C_ne_zero x)),rfl⟩

def classes (ℓ : ℕ) (T : K[X]) := T.support.image (fun i => i % ℓ)

variable (ℓ : ℕ) [CharP K ℓ]

theorem drop_class {a : ℕ} (ha : a ∈ T.support) :
    (classes ℓ (lower a T)).card < (classes ℓ T).card := by
  have sub : classes ℓ (lower a T) ⊆ (classes ℓ T).erase (a%ℓ) := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    rw [mem_support_iff,coeff_lower] at hi
    obtain ⟨ne,mem⟩ := mul_ne_zero_iff.mp hi
    refine mem_erase.mpr ⟨fun eq => ne ?_,mem_image.mpr ⟨i,mem_support_iff.mpr mem,rfl⟩⟩
    change i%ℓ = a%ℓ at eq
    rw [CharP.cast_eq_mod K ℓ i,eq,← CharP.cast_eq_mod K ℓ a,sub_self]
  exact (card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_image.mpr ⟨a,ha,rfl⟩))

/-- The residue count, often sharper than raw sparsity. -/
theorem residue_bound (hx : x ≠ 0) (ht : T ≠ 0) :
    T.rootMultiplicity x % ℓ < (classes ℓ T).card := by
  induction h : T.rootMultiplicity x using Nat.strong_induction_on generalizing T with
  | h m ih =>
    obtain ⟨a,ha⟩ := support_nonempty.mpr ht
    by_cases dv : ℓ ∣ m
    · rw [Nat.mod_eq_zero_of_dvd dv]
      exact card_pos.mpr ⟨_,mem_image.mpr ⟨a,ha,rfl⟩⟩
    cases m with
    | zero => exact (dv (dvd_zero _)).elim
    | succ k =>
      obtain ⟨hne,hm⟩ := drop_one hx ht h (mt (CharP.cast_eq_zero_iff K ℓ _).mp dv) a
      have small := ih k (Nat.lt_succ_self k) hne hm
      have b := drop_class ℓ ha
      have le : (k+1)%ℓ ≤ k%ℓ+1 := by
        rw [← Nat.mod_add_mod k ℓ 1]
        exact Nat.mod_le _ _
      omega

theorem sparse_bound (hx : x ≠ 0) (ht : T ≠ 0) :
    T.rootMultiplicity x % ℓ < T.support.card :=
  (residue_bound ℓ hx ht).trans_le card_image_le

private theorem pow_mult (hq : Q ≠ 0) (x : K) (k : ℕ) :
    (Q^k).rootMultiplicity x = k * Q.rootMultiplicity x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq),
      ih,Nat.succ_mul]

/-- All occupied exponents lie in one residue class modulo ℓ. -/
def Single (ℓ : ℕ) (T : K[X]) : Prop :=
  ∀ i ∈ T.support, ∀ j ∈ T.support, i%ℓ = j%ℓ

theorem single_residue (hx : x ≠ 0) (ht : T ≠ 0) (single : Single ℓ T) :
    T.rootMultiplicity x % ℓ = 0 := by
  have h : (classes ℓ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact single i hi j hj
  have := residue_bound ℓ hx ht
  omega

/-- Works at a root of any multiplicity and with any power k. -/
theorem product_residue (hx : x ≠ 0) (ht : T ≠ 0) (hq : Q ≠ 0)
    (k : ℕ) (single : Single ℓ (T*Q^k)) :
    (T.rootMultiplicity x + k * Q.rootMultiplicity x) % ℓ = 0 := by
  have hn := mul_ne_zero ht (pow_ne_zero k hq)
  have h := single_residue ℓ hx hn single
  rwa [rootMultiplicity_mul hn,pow_mult hq] at h

/-- A root of multiplicity one in Q forces at least ℓ−k+1
different exponent classes in T when 0 < k < ℓ. -/
theorem simple_bound (hx : x ≠ 0) (ht : T ≠ 0) (simple : Q.rootMultiplicity x = 1)
    {k : ℕ} (hk : 0 < k) (small : k < ℓ) (single : Single ℓ (T*Q^k)) :
    T.rootMultiplicity x % ℓ = ℓ-k ∧ ℓ-k+1 ≤ (classes ℓ T).card := by
  have hq : Q ≠ 0 := by
    rintro rfl
    simp at simple
  have h := product_residue ℓ hx ht hq k single
  rw [simple,mul_one,← Nat.mod_add_mod _ ℓ k] at h
  have hr := Nat.mod_lt (T.rootMultiplicity x) (hk.trans small)
  have eq : T.rootMultiplicity x % ℓ + k = ℓ := by
    by_cases low : T.rootMultiplicity x % ℓ + k < ℓ
    · rw [Nat.mod_eq_of_lt low] at h
      omega
    rw [Nat.mod_eq_sub_mod (le_of_not_gt low),Nat.mod_eq_of_lt (by omega)] at h
    omega
  have := residue_bound ℓ hx ht
  omega

/-- Half-power obstruction. In particular T must have at least
(ℓ+3)/2 nonzero terms. -/
theorem half_power (prime : ℓ.Prime) (odd : ℓ ≠ 2)
    (hx : x ≠ 0) (ht : T ≠ 0) (simple : Q.rootMultiplicity x = 1)
    (single : Single ℓ (T*Q^((ℓ-1)/2))) :
    (ℓ+3)/2 ≤ (classes ℓ T).card ∧ (ℓ+3)/2 ≤ T.support.card := by
  have h := prime.two_le
  have bound := (simple_bound ℓ hx ht simple (k:=(ℓ-1)/2) (by omega)
    (by omega) single).2
  have le : (ℓ+3)/2 ≤ (classes ℓ T).card := by omega
  exact ⟨le,le.trans card_image_le⟩

/-- Even at a multiple root of Q, the half-power hypothesis fixes the
double of the residue for T. -/
theorem double_residue (odd : Odd ℓ) (hx : x ≠ 0) (ht : T ≠ 0) (hq : Q ≠ 0)
    (single : Single ℓ (T*Q^((ℓ-1)/2))) :
    (2 * (T.rootMultiplicity x % ℓ)) % ℓ = Q.rootMultiplicity x % ℓ := by
  let m := T.rootMultiplicity x
  let r := Q.rootMultiplicity x
  let k := (ℓ-1)/2
  have z : (m+k*r)%ℓ = 0 := product_residue ℓ hx ht hq k single
  have he : 2*k+1 = ℓ := by unfold k; rw [Nat.odd_iff] at odd; omega
  have eq : 2*m + ℓ*r = r + 2*(m+k*r) := by rw [← he]; ring
  change (2*(m%ℓ))%ℓ = r%ℓ
  rw [Nat.mul_mod_mod,← Nat.add_mul_mod_self_left (2*m) ℓ r,eq,
    ← Nat.add_mod_mod,← Nat.mul_mod_mod 2 (m+k*r) ℓ,z]
  simp

/-- An odd residue r for Q forces (ℓ+r)/2 as the residue for T.
The simple-root case corresponds to r = 1. -/
theorem odd_residue_bound (odd : Odd ℓ) (hx : x ≠ 0) (ht : T ≠ 0)
    (hr : Odd (Q.rootMultiplicity x % ℓ)) (single : Single ℓ (T*Q^((ℓ-1)/2))) :
    T.rootMultiplicity x % ℓ = (ℓ + Q.rootMultiplicity x % ℓ) / 2 ∧
    (ℓ + Q.rootMultiplicity x % ℓ) / 2 + 1 ≤ (classes ℓ T).card := by
  have hq : Q ≠ 0 := by
    rintro rfl
    simp at hr
  have h := double_residue ℓ odd hx ht hq single
  have lt := Nat.mod_lt (T.rootMultiplicity x) odd.pos
  rw [Nat.odd_iff] at hr
  by_cases low : 2 * (T.rootMultiplicity x % ℓ) < ℓ
  · rw [Nat.mod_eq_of_lt low] at h
    omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt low),Nat.mod_eq_of_lt (by omega)] at h
  have := residue_bound ℓ hx ht
  omega

#print axioms double_residue
#print axioms odd_residue_bound
#print axioms drop_one
#print axioms drop_class
#print axioms residue_bound
#print axioms sparse_bound
#print axioms single_residue
#print axioms product_residue
#print axioms simple_bound
#print axioms half_power

end FirstPrimes.SparseMultiplicity
