import Mathlib.Tactic.LinearCombination
import CyclotomicSquares

/-!
The algebraic step common to the four-factor covers, over any field.
The twist values are independent inputs. In particular they need not come
from a linear function of the conjugates.
-/
namespace FirstPrimes.FourConjugates
variable {K : Type*} [Field K]

/-- q = sQ, t = s(P²/Q - 2), δ the shared sign, c the local twist value. -/
def Branch (q t δ x c : K) (e : ℕ) : Prop :=
  ∃ w : K, q * (t-x) = δ * c * (2-x)^e * w^2

variable {q t δ π a b d f A B D F u z : K} {e : ℕ}

/-- Absorb the ratio (2−x)/π without assuming a square root of π. -/
theorem normalize (hq : q ≠ 0) (h : Branch q t δ a A e) (ha : ∃ r, 2-a = π*r^2) :
    ∃ w, A*(t-a) = (δ*π^e/q)*w^2 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨r,hr⟩ := ha
  refine ⟨A*r^e*v, ?_⟩
  rw [hr, mul_pow, ← pow_mul, mul_comm 2 e, pow_mul] at hv
  field_simp
  linear_combination A * hv

/-- Four common square classes always give a square, including a common
nonsquare sign. The same argument works already for a pair. -/
theorem square_four {m : K}
    (ha : ∃ w, A*(t-a) = m*w^2) (hb : ∃ w, B*(t-b) = m*w^2)
    (hd : ∃ w, D*(t-d) = m*w^2) (hf : ∃ w, F*(t-f) = m*w^2) :
    ∃ z, z^2 = A*B*D*F*(t-a)*(t-b)*(t-d)*(t-f) := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,hk⟩ := hb
  obtain ⟨l,hl⟩ := hd
  obtain ⟨n,hn⟩ := hf
  refine ⟨m^2*j*k*l*n, ?_⟩
  calc
    _ = (m*j^2)*(m*k^2)*(m*l^2)*(m*n^2) := by ring
    _ = _ := by rw [← hj, ← hk, ← hl, ← hn]; ring

def scale (u b d f : K) := u*(f-b)*(f-d)
def root₁ (u a b d f : K) := u*(a-b)*(f-d)
def root₂ (u a b d f : K) := u*(a-d)*(f-b)
def X (u a b d f t : K) := scale u b d f * (t-a)/(t-f)
def Y (u a b d f t z : K) := scale u b d f * (f-a)*z/(t-f)^2
def cubic (u a b d f x : K) := x * (x-root₁ u a b d f) * (x-root₂ u a b d f)

/-- The exact error term also records when the converse would require nonzero scaling. -/
theorem ordinate_identity (ht : t ≠ f) :
    Y u a b d f t z ^ 2 - cubic u a b d f (X u a b d f t) =
      (scale u b d f * (f-a)/(t-f)^2)^2 *
      (z^2 - u*(t-a)*(t-b)*(t-d)*(t-f)) := by
  have hne := sub_ne_zero.mpr ht
  have hb : X u a b d f t - root₁ u a b d f =
      u*(f-d)*(f-a)*(t-b)/(t-f) := by
    unfold X scale root₁
    field_simp
    ring
  have hd : X u a b d f t - root₂ u a b d f =
      u*(f-b)*(f-a)*(t-d)/(t-f) := by
    unfold X scale root₂
    field_simp
    ring
  rw [cubic, hb, hd]
  unfold Y X
  have hm : scale u b d f = u*(f-b)*(f-d) := rfl
  field_simp
  rw [hm]
  ring

theorem quartic_to_cubic (ht : t ≠ f)
    (hz : z^2 = u*(t-a)*(t-b)*(t-d)*(t-f)) :
    Y u a b d f t z ^ 2 = cubic u a b d f (X u a b d f t) := by
  apply sub_eq_zero.mp
  rw [ordinate_identity ht, hz, sub_self, mul_zero]

theorem four_to_cubic (hq : q ≠ 0) (ht : t ≠ f)
    (ha : Branch q t δ a A e) (hb : Branch q t δ b B e)
    (hd : Branch q t δ d D e) (hf : Branch q t δ f F e)
    (pa : ∃ r, 2-a = π*r^2) (pb : ∃ r, 2-b = π*r^2)
    (pd : ∃ r, 2-d = π*r^2) (pf : ∃ r, 2-f = π*r^2) :
    ∃ z, z^2 = A*B*D*F*(t-a)*(t-b)*(t-d)*(t-f) ∧
       Y (A*B*D*F) a b d f t z ^ 2 = cubic (A*B*D*F) a b d f (X (A*B*D*F) a b d f t) := by
  obtain ⟨w,hw⟩ := square_four (normalize hq ha pa) (normalize hq hb pb)
    (normalize hq hd pd) (normalize hq hf pf)
  exact ⟨w, hw, quartic_to_cubic ht hw⟩

end FirstPrimes.FourConjugates
