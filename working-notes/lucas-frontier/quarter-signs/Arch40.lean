import LucasEndpoint
import Mathlib.Analysis.Complex.ExponentialBounds
/- Algebraic and numerical implications in the degree-30 aggregate argument.
   The cyclotomic and spectral estimates remain explicit inputs. -/
namespace Granville.Arch40

/-- The 30th-power obstruction cannot occur for both labels differing
    by a primitive cube root when the ground field has no ninth roots of unity
    of order nine. -/
theorem thirdPair {G : Type*} [CommGroup G]
    (hμ : ∀ t : G, t^9 = 1 → t^3 = 1)
    (z w : G) (h : (z^30 / w^30)^3 = 1) : z^30 = w^30 := by
  rw [← div_pow] at h
  have hm : ((z/w)^10)^9 = 1 := by
    rw [← pow_mul]
    rw [← pow_mul] at h
    exact h
  have h' := hμ _ hm
  rw [← pow_mul,div_pow] at h'
  exact div_eq_one.mp h'

/-- A root fixed by a commuting symmetry moving all nontrivial fifth roots
    is automatically fixed by every symmetry preserving its fifth power. -/
theorem fixedFifth {G : Type*} [CommGroup G]
    (s t : G ≃* G) (hc : Function.Commute s t)
    (hu : ∀ z : G, z^5 = 1 → s z = z → z = 1)
    (x : G) (hx : s x = x) (ht : t (x^5) = x^5) : t x = x := by
  apply div_eq_one.mp
  apply hu
  · rw [div_pow,← map_pow,ht,div_eq_one]
  · rw [map_div,hc x,hx]

/-- After summing over all primitive labels, the cyclotomic mass has
    no field-orbit factor. H is k times logarithmic height times phi(m).
    rho is phi(n)/(k phi(m)). -/
theorem aggregate {H ρ S T loss fees gain : ℝ} (hH : 0 < H)
    (hρ : ρ ≤ 1)
    (hl : ρ * H ≤ T + loss)
    (hu : T ≤ S + (1-gain)*H + fees)
    (hb : loss + fees < (ρ - 1 + gain - 0.011)*H) :
    0.011*(ρ*H) < S := by
  linarith [mul_le_mul_of_nonneg_right hρ hH.le]

#print axioms thirdPair
#print axioms fixedFifth
#print axioms aggregate
end Granville.Arch40
