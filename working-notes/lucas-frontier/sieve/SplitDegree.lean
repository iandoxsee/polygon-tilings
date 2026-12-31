import PoleCount
import PoleOffset

/-! A degree-eight bound for all four dyadic rows from the constancy
input at odd level. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitDegree
open Finset Polynomial FourierFilter PoleCount
variable {K : Type*} [Field K] [CharP K 2]

/-- r=2 for one power of f, r=4 for F or its square.
Use 1/(1+x) for x/(1+x). The extra ones cancel in pairs. -/
def row (r k : ℕ) (a : K) : K := (a⁻¹ + (a⁻¹)^r)^(2^k)
def response (D r k : ℕ) (x : K) : K :=
  ∑ d ∈ D.divisors, row r k (1+x^d)

theorem row_sq (r k : ℕ) (a : K) : row r k (a^2) = (row r k a)^2 := by
  unfold row
  rw [← inv_pow, pow_right_comm _ 2 r, ← CharTwo.add_sq, pow_right_comm]

theorem response_sq (D r k : ℕ) (x : K) :
    response D r k (x^2) = (response D r k x)^2 := by
  rw [response, response, sum_pow_char]
  apply sum_congr rfl
  intro d _
  rw [← row_sq, CharTwo.add_sq, one_pow, pow_right_comm]

theorem row_sum {ι : Type*} (s : Finset ι) (a : ι → K) (r k : ℕ)
    (h : r = 2 ∨ r = 4) (van : ∑ j ∈ s, (row r k (a j) + (row r k (a j))^2) = 0) :
    ∑ j ∈ s, signal (a j) = 0 := by
  have step (i : ℕ) (hi : ∑ j ∈ s, (row r (i+1) (a j) + (row r (i+1) (a j))^2) = 0) :
      ∑ j ∈ s, (row r i (a j) + (row r i (a j))^2) = 0 := by
    apply sq_eq_zero_iff.mp
    rw [sum_pow_char]
    refine Eq.trans (sum_congr rfl ?_) hi
    intro j _
    simp only [CharTwo.add_sq, row, pow_succ 2 i, pow_mul]
  have base : ∑ j ∈ s, (row r 0 (a j) + (row r 0 (a j))^2) = 0 := by
    induction k with
    | zero => exact van
    | succ i ih => exact ih (step i van)
  simp only [row, pow_zero, pow_one, CharTwo.add_sq, ← pow_mul] at base
  rcases h with rfl|rfl
  · have aux := congrArg (fun x : K => x + x^2) base
    simp only [sum_pow_char, ← sum_add_distrib, CharTwo.add_sq, ← pow_mul] at aux
    rw [show (0 : K) + 0^2 = 0 by simp] at aux
    refine Eq.trans (sum_congr rfl ?_) aux
    intro j _
    unfold signal
    ring_nf
    have three : (3:K) = 1 := by
      calc
        _ = (1:K) + 1 + 1 := by ring
        _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
    simp [three]
  · refine Eq.trans (sum_congr rfl ?_) base
    intro j _
    unfold signal
    ring

variable {N D : ℕ} [NeZero N] {z : K}
def corners (N D : ℕ) := (repeated N).powerset ×ˢ D.divisors
def off (N : ℕ) (z : K) (A : Finset ℕ) := ∏ p ∈ A, z^(N/p)
noncomputable def factor (N : ℕ) (z : K) (i : Finset ℕ × ℕ) : K[X] :=
  1 + (X * C (off N z i.1))^i.2

omit [CharP K 2] [NeZero N] in
theorem eval_factor (i : Finset ℕ × ℕ) (x : K) :
    (factor N z i).eval x = 1 + (x * off N z i.1)^i.2 := by simp only [factor, eval_add, eval_mul, eval_pow, eval_one, eval_X, eval_C]

omit [CharP K 2] in
theorem factor_deg (N D : ℕ) (z : K) :
    ∑ i ∈ corners N D, (factor N z i).natDegree ≤
      2^(repeated N).card * ∑ d ∈ D.divisors, d := by
  calc
    _ ≤ ∑ i ∈ corners N D, i.2 := by
      apply sum_le_sum
      intro i _
      unfold factor
      apply natDegree_add_le_of_degree_le
      · simp
      rw [natDegree_pow]
      have h : (X * C (off N z i.1)).natDegree ≤ (X : K[X]).natDegree + (C (off N z i.1)).natDegree := natDegree_mul_le
      rw [natDegree_X, natDegree_C, add_zero] at h
      exact (Nat.mul_le_mul_left i.2 h).trans (by simp)
    _ = _ := by simp [corners, sum_product, card_powerset]

theorem vanish (hz : IsPrimitiveRoot z N) (hn : ¬2 ∣ N) (r k : ℕ) (hr : r=2 ∨ r=4)
    (b : ZMod N → K) (value : ∀ y, IsUnit y → b y = response D r k (ch z y))
    (support : ∀ y, ¬IsUnit y → b y = 0)
    (constant : ∀ j l, IsUnit j → IsUnit l → fourier z b j = fourier z b l)
    {x : ZMod N} (hx : IsUnit x) :
    ∑ j ∈ corners N D, signal ((factor N z j).eval (z^x.val)) = 0 := by
  apply row_sum _ _ r k hr
  have v := constant_filter hz hn _ b value support constant hx
  rw [corners, sum_product]
  refine Eq.trans (sum_congr rfl ?_) v
  intro A _
  dsimp only
  rw [response_sq, response, sum_pow_char, ← sum_add_distrib]
  simp only [eval_factor, off]

theorem degree_eight (hz : IsPrimitiveRoot z N) {w : K} (hw : IsPrimitiveRoot w D)
    (hn : 1 < N) (odd : Odd N) (hd : 0 < D) (cop : Nat.Coprime N D)
    (r k : ℕ) (hr : r=2 ∨ r=4) (b : ZMod N → K)
    (value : ∀ y, IsUnit y → b y = response D r k (ch z y))
    (support : ∀ y, ¬IsUnit y → b y = 0)
    (constant : ∀ j l, IsUnit j → IsUnit l → fourier z b j = fourier z b l) :
    N.totient ≤ 8 * 2^(repeated N).card * ∑ d ∈ D.divisors, d := by
  let f : (ZMod N)ˣ → K := fun x => z ^ (x : ZMod N).val
  have inj : Function.Injective f := by
    intro x y e
    exact Units.ext (ZMod.val_injective N (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e))
  have add (x : K) : 1+x = 0 ↔ x = 1 := by
    rw [← show (1:K) + 1 = 0 from CharTwo.add_self_eq_zero _, add_right_inj]
  rw [← ZMod.card_units_eq_totient, mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left 8 (factor_deg N D z))
  refine PoleCount.count _ _ w (∅,D) ?_ ?_ f inj ?_ ?_
  · simp [corners, Nat.mem_divisors, hd.ne']
  · rintro ⟨A,d⟩ h
    obtain ⟨ha,hdiv⟩ := mem_product.mp h
    rw [eval_factor, add, Prod.mk.injEq]
    exact PoleOffset.pole_iff hz hw cop hd A ha d hdiv
  · rintro x ⟨A,d⟩ h
    obtain ⟨ha,hdiv⟩ := mem_product.mp h
    rw [eval_factor, Ne, add]
    exact PoleOffset.safe hz cop hd A ha d hdiv hn x x.isUnit
  · intro x
    exact vanish hz odd.not_two_dvd_nat r k hr b value support constant x.isUnit

#print axioms row_sum
#print axioms vanish
#print axioms degree_eight
end FirstPrimes.SplitDegree
