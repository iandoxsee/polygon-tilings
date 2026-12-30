import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace FirstPrimes.PairedOrder
variable {R : Type*} [CommRing R] [IsDomain R]

-- Work before truncation, for example in a Laurent polynomial ring.
-- p is the local parameter Z-1. Inversion carries p to a unit times p.
theorem half (p : R) (nz : p ≠ 0)
    (prime : ∀ a b : R, p ∣ a*b → p ∣ a ∨ p ∣ b)
    (s : R →+* R) (inv : ∀ x, s (s x) = x)
    (u v : R) (uv : u*v = 1) (pres : s p = p*u)
    (k : ℕ) (f : R) (paired : p^(2*k) ∣ f * s f) : p^k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega, pow_add, sq] at paired
    have dd : p ∣ f * s f := dvd_trans (dvd_mul_of_dvd_right (dvd_mul_right p p) _) paired
    have d : p ∣ f := by
      rcases prime f (s f) dd with h | ⟨g,h⟩
      · exact h
      · refine ⟨u*s g, ?_⟩
        have e := congrArg s h
        rw [inv, map_mul, pres, mul_assoc] at e
        exact e
    obtain ⟨g,rfl⟩ := d
    have low : p^(2*k) ∣ g * s g := by
      obtain ⟨w,hw⟩ := paired
      rw [map_mul,pres] at hw
      refine ⟨w*v, ?_⟩
      apply mul_left_cancel₀ (mul_ne_zero nz nz)
      calc
        _ = p*g*(p*u*s g)*v := by
          rw [show p*g*(p*u*s g)*v = (p*p)*(g*s g)*(u*v) by ring, uv, mul_one]
        _ = _ := by rw [hw]; ring
    obtain ⟨x,hx⟩ := ih g low
    exact ⟨x, by rw [hx,pow_succ']; ring⟩

#print axioms half
end FirstPrimes.PairedOrder
