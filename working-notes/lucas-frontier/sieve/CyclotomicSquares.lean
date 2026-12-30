import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The real cyclotomic field contains the traces of all powers of ζ once it
contains ζ + ζ⁻¹.  Odd exponents give a common square class for 2 minus
the trace.  This proof is purely algebraic and does not use the complex
embedding or a class number calculation.
-/
namespace FirstPrimes.FourConjugates
variable {K L : Type*} [Field K] [Field L] (ι : K →+* L)
variable {x : K} {z : L}

private theorem inj : Function.Injective ι := by
  intro a b hab
  by_contra hn
  have h := congrArg ι (mul_inv_cancel₀ (sub_ne_zero.mpr hn))
  rw [map_mul, map_one, map_sub, hab, sub_self, zero_mul] at h
  exact zero_ne_one h

theorem trace_powers (hz : z ≠ 0) (hx : ι x = z + z⁻¹) (m : ℕ) :
    ∃ a : K, ι a = z^m + (z^m)⁻¹ := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨1 + 1, by simp⟩
  | one => exact ⟨x, by simpa using hx⟩
  | more n hn hn1 =>
    obtain ⟨b,hb⟩ := hn
    obtain ⟨a,ha⟩ := hn1
    refine ⟨x*a-b, ?_⟩
    rw [map_sub, map_mul, hx, ha, hb, pow_succ, pow_succ, pow_succ]
    field_simp
    ring

/-- The symmetric sum 1 + ∑ⱼ₌₁ᵐ (zʲ + z⁻ʲ), with denominators cleared. -/
theorem symmetric_sum (hz : z ≠ 0) (hx : ι x = z + z⁻¹) (m : ℕ) :
    ∃ w : K, ι w * z^m * (z-1) = z^(2*m+1)-1 := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨a, ha⟩ := trace_powers ι hz hx (n+1)
    refine ⟨w+a, ?_⟩
    rw [map_add, ha, add_mul, add_mul,
      show ι w * z^(n+1) * (z-1) = ι w * z^n * (z-1) * z by rw [pow_succ]; ring,
      hw, show 2*(n+1)+1 = (2*n+1)+2 by omega, pow_add, pow_succ, pow_mul, pow_succ]
    field_simp
    ring

theorem odd_trace_square {a : K} (hz : z ≠ 0) (hx : ι x = z + z⁻¹) (m : ℕ)
    (ha : ι a = z^(2*m+1) + (z^(2*m+1))⁻¹) :
    ∃ w : K, 2-a = (2-x)*w^2 := by
  obtain ⟨w,hw⟩ := symmetric_sum ι hz hx m
  refine ⟨w, (inj ι) ?_⟩
  rw [map_sub, map_mul, map_sub, map_ofNat, ha, hx, map_pow]
  have h : z^(2*m+1) ≠ 0 := pow_ne_zero _ hz
  apply mul_right_cancel₀ h
  calc
    _ = -(z^(2*m+1)-1)^2 := by field_simp; ring
    _ = _ := by rw [← hw, pow_succ z (2*m), mul_comm 2 m, pow_mul]; field_simp; ring

theorem double_trace_square {a b : K} {t : L} (ht : t ≠ 0)
    (ha : ι a = t^2 + (t^2)⁻¹) (hb : ι b = t + t⁻¹) : 2+a = b^2 := by
  apply (inj ι)
  rw [map_add, map_ofNat, map_pow, ha, hb]
  field_simp
  ring

end FirstPrimes.FourConjugates

namespace FirstPrimes.FourConjugates
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
variable {x a : K} {z : L} {N : ℕ}

/-- A trace of a power of z in K. -/
def IsTrace (ι : K →+* L) (z : L) (a : K) : Prop :=
  ∃ n : ℕ, ι a = z^n + (z^n)⁻¹

/-- Adding the odd period allows either parity of exponent. -/
theorem trace_classes (hz : z ≠ 0) (hN : N % 2 = 1) (ho : z^N = 1)
    (hx : ι x = z + z⁻¹) (ha : IsTrace ι z a) :
    (∃ r, 2-a = (2-x)*r^2) ∧ ∃ r, 2+a = r^2 := by
  obtain ⟨m,hm⟩ := ha
  have hm' : ι a = z^(m+N) + (z^(m+N))⁻¹ := by rw [pow_add, ho, mul_one, hm]
  constructor
  · by_cases h : m % 2 = 1
    · rw [show m = 2*(m/2)+1 by omega] at hm
      exact odd_trace_square ι hz hx _ hm
    · rw [show m+N = 2*((m+N)/2)+1 by omega] at hm'
      exact odd_trace_square ι hz hx _ hm'
  · have even : ∀ l : ℕ, ι a = z^(l*2) + (z^(l*2))⁻¹ → ∃ r, 2+a = r^2 := by
      intro l hl
      obtain ⟨r,hr⟩ := trace_powers ι hz hx l
      rw [pow_mul] at hl
      exact ⟨r, double_trace_square ι (pow_ne_zero l hz) hl hr⟩
    by_cases h : m % 2 = 0
    · rw [show m = (m/2)*2 by omega] at hm
      exact even _ hm
    · rw [show m+N = ((m+N)/2)*2 by omega] at hm'
      exact even _ hm'
end FirstPrimes.FourConjugates
