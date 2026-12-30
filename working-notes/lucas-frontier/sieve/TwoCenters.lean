import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/- Two reflection symmetries on a punctured prime cycle. -/
namespace TwoCenters

variable {p : ℕ} [Fact p.Prime] {B : Type*} [AddGroup B]

omit [AddGroup B] in
theorem along (G : ZMod p → B) (s : ZMod p) (hs : s ≠ 0)
    (h : ∀ x : ZMod p, x ≠ 0 → x + s ≠ 0 → G x = G (x+s))
    (z : ZMod p) (hz : z ≠ 0) : G z = G s := by
  have path : ∀ k : ℕ, (k : ZMod p)*s ≠ 0 → G ((k : ZMod p)*s) = G s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      intro hn
      by_cases zero : (k : ZMod p)*s = 0
      · rw [zero, zero_add]
      · exact (h _ zero hn).symm.trans (ih zero)
  have key : ((z/s).val : ZMod p) * s = z := by
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ z hs]
  specialize path (z/s).val
  rw [key] at path
  exact path hz

theorem separate (F G : ZMod p → B) (a : ZMod p) (ha : a+a ≠ 0)
    (hf : ∀ x, F (-x) = F x) (hg : ∀ x, G (-x) = G x)
    (c : B) (law : ∀ v, v ≠ 0 → v ≠ a → F v + G (v-a) = c)
    (z : ZMod p) (hz : z ≠ 0) : G z = G (a+a) := by
  apply along G _ ha _ _ hz
  intro x hx hx'
  by_cases hv : x+a = 0
  · have e : x+(a+a) = -x := by
      rw [← add_assoc, hv, zero_add, eq_neg_iff_add_eq_zero, add_comm, hv]
    rw [e, hg]
  have h₁ := law (x+a) hv (by simpa using hx)
  have h₂ := law (-(x+a)) (neg_ne_zero.mpr hv) (by
    intro eq
    apply hx'
    rw [← add_assoc, add_eq_zero_iff_neg_eq]
    exact eq)
  rw [hf, show -(x+a)-a = -(x+(a+a)) by ring, hg] at h₂
  rw [add_sub_cancel_right] at h₁
  exact add_left_cancel (h₁.trans h₂.symm)

#print axioms separate
end TwoCenters
