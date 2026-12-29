import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Characteristic-two obstruction in spectrum.md. After changing variables,
   the Fourier sum of the parity of the least residue is the odd-power sum. -/
namespace LucasSpectrum

variable {K : Type*} [Field K] [CharP K 2] {x y : K} {s : ℕ}

def single (x : K) : K := 1 / (1 + x)
def paired (x : K) : K := x / (1 + x)^2

lemma denominator (hx : x ≠ 1) : 1 + x ≠ 0 := by
  intro h
  exact hx (add_left_cancel (h.trans (CharTwo.add_self_eq_zero 1).symm))

theorem odd_sum (x : K) (m : ℕ) (h : x^(2*m+1) = 1) (hx : x ≠ 1) :
    (∑ i ∈ Finset.range m, x^(2*i+1)) = single x := by
  have hd := denominator hx
  have ht : (2:K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  have hg : (x^2 - 1) = (1+x)^2 := by
    rw [add_sq, ht, zero_mul, zero_mul, add_zero, one_pow, sub_eq_add_neg,
        show -(1:K) = 1 from neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero 1)]
    exact add_comm _ _
  simp_rw [pow_add, pow_one, pow_mul]
  rw [← Finset.sum_mul, single, eq_div_iff hd]
  apply mul_right_cancel₀ hd
  rw [one_mul, mul_assoc, ← sq, ← hg, mul_comm _ x, mul_assoc, geom_sum_mul,
      mul_sub, mul_one, ← pow_mul, mul_comm x, ← pow_succ, h, sub_eq_add_neg,
      show -x = x from neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero x)]

theorem combine (hx : x ≠ 1) : single x + single (x^2) = paired x := by
  have hd := denominator hx
  have ht : (2:K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  have hg : 1 + x^2 = (1+x)^2 := by
    rw [add_sq, ht, zero_mul, zero_mul, add_zero, one_pow]
  unfold single paired
  rw [hg]
  field_simp
  linear_combination CharTwo.add_self_eq_zero (1:K)

theorem pair_collision (hx : x ≠ 1) (hy : y ≠ 1)
    (h : paired x = paired y) : x = y ∨ x*y = 1 := by
  have hd := denominator hx
  have he := denominator hy
  unfold paired at h
  field_simp at h
  have e : (x-y)*(1-x*y) = 0 := by linear_combination h
  simpa [sub_eq_zero, eq_comm (a := (1:K))] using mul_eq_zero.mp e

theorem two_values (hs : 3 < s) (hx : IsPrimitiveRoot x s) :
    paired x ≠ paired (x^2) := by
  have hn : x^2 ≠ 1 := fun h =>
    absurd (Nat.le_of_dvd (by decide : 0<2) ((hx.pow_eq_one_iff_dvd 2).mp h))
      (by omega)
  intro h
  rcases pair_collision (hx.ne_one (by omega)) hn h with e|e
  · have := hx.pow_inj (show 1 < s by omega) (show 2 < s by omega) (by simpa using e)
    omega
  · have := (hx.pow_eq_one_iff_dvd 3).mp (by rw [show x^3=x*x^2 by ring, e])
    exact (not_le.mpr hs) (Nat.le_of_dvd (by decide) this)

end LucasSpectrum
#print axioms LucasSpectrum.odd_sum
#print axioms LucasSpectrum.combine
#print axioms LucasSpectrum.pair_collision
#print axioms LucasSpectrum.two_values
