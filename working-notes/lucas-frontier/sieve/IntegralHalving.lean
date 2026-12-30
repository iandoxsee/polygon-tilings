import BinarySync
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Hom.Defs

/-!
A direct integral halving step. Work over the ring of elements integral at
the dyadic places. Scaling the abscissa by 4^n removes denominators.
Once the three square roots agree modulo 4, the next integral abscissa
has exactly the same residue. The proof does not use the group law.
-/
namespace FirstPrimes.BinarySync
variable {R B W : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsReduced B]
  [AddCommGroup W]

structure Dyadic (ρ : R →+* B) : Prop where
  two : (2:R) ≠ 0
  char : (2:B) = 0
  ker : ∀ x : R, ρ x = 0 ↔ 2 ∣ x

variable {ρ : R →+* B} {r t U V Z X : R} {i j L I J r₀ t₀ : B} {O : B × B →+ W}

/-- At depth n+1, X is the abscissa multiplied by 4^(n+1). -/
def Scaled (r t : R) (n : ℕ) (X : R) :=
  IsSquare (X * (X-4*(4^n*r)) * (X-4*(4^n*t)))

def Roots (r t : R) (n : ℕ) (X U V Z : R) :=
  U^2 = X ∧ V^2 = X-4*(4^n*r) ∧ Z^2 = X-4*(4^n*t)

/-- i = ((U−V)/2)/U in the residue ring. -/
def Ratio (ρ : R →+* B) (U V : R) (i : B) :=
  ∃ D : R, U-V = 2*D ∧ ρ D = i*ρ U

/-- First prove the ring version of the Artin–Schreier equation, without
any division in the residue ring. -/
theorem ratio_equation (H : Dyadic ρ) (h : U^2 - V^2 = 4*r) (hU : IsUnit (ρ (U^2))) :
    ∃ i, Ratio ρ U V i ∧ AS i * ρ (U^2) = ρ r := by
  have h4 : (4:B) = 0 := by rw [show (4:B) = 2*2 by ring, H.char, zero_mul]
  have hh := congrArg ρ h
  rw [map_sub, map_pow, map_pow, map_mul, map_ofNat, h4, zero_mul] at hh
  have hz : ρ (U-V) = 0 := by
    rw [map_sub]
    apply isNilpotent_iff_eq_zero.mp
    refine ⟨2, ?_⟩
    linear_combination hh + ((ρ V)^2 - ρ U*ρ V)*H.char
  obtain ⟨d,hd⟩ := (H.ker _).mp hz
  have hr : d*(U-d) = r := by
    apply mul_left_cancel₀ (show (4:R) ≠ 0 by
      rw [show (4:R) = 2*2 by ring]; exact mul_ne_zero H.two H.two)
    linear_combination h - (U+V-2*d)*hd
  rw [map_pow] at hU
  obtain ⟨m₀,hm₀⟩ := isUnit_iff_exists_inv.mp hU
  let m := ρ U * m₀
  have hm : ρ U*m = 1 := by unfold m; rw [←mul_assoc, ←pow_two, hm₀]
  have hdi : ρ d = (ρ d*m)*ρ U := by rw [mul_assoc, mul_comm m, hm, mul_one]
  refine ⟨ρ d*m, ⟨d,hd,hdi⟩, ?_⟩
  rw [← hr,map_mul,map_sub,map_pow]
  unfold AS
  linear_combination (-ρ U + (ρ d*m)*ρ U + ρ d)*hdi

omit [IsDomain R] [IsReduced B] in
/-- Adjust the global sign, simultaneously at all components. -/
theorem align (h : Ratio ρ U V i) (hc : Constant i) :
    ∃ P : R, ρ P = ρ U ∧ 4*(P*(U-P)) = U^2 - V^2 := by
  obtain ⟨D,hD,hρ⟩ := h
  rcases hc with rfl|rfl
  · refine ⟨U-D, ?_, ?_⟩
    · rw [map_sub,hρ,zero_mul,sub_zero]
    · linear_combination -(U+V-2*D)*hD
  · refine ⟨D, ?_, ?_⟩
    · rw [hρ,one_mul]
    · linear_combination -(U+V-2*D)*hD

omit [IsReduced B] in
/-- Produce the next abscissa P*Q and an explicit ordinate P*Q*C. -/
theorem integral_step (H : Dyadic ρ) {n : ℕ}
    (hr : Roots r t (n+1) X U V Z)
    (hi : Ratio ρ U V i) (hj : Ratio ρ U Z j) (hc : Constant i ∧ Constant j) :
    ∃ X', Scaled r t n X' ∧ ρ X' = ρ X := by
  obtain ⟨hu,hv,hz⟩ := hr
  obtain ⟨P,hP,hp⟩ := align hi hc.1
  obtain ⟨Q,hQ,hq⟩ := align hj hc.2
  have h4 : (4:R) ≠ 0 := by
    rw [show (4:R) = 2*2 by ring]; exact mul_ne_zero H.two H.two
  let C := P+Q-U
  have hp' : P*Q-4*(4^n*r) = P*C := by
    apply mul_left_cancel₀ h4
    unfold C
    rw [pow_succ'] at hv
    linear_combination hp + hu - hv
  have hq' : P*Q-4*(4^n*t) = Q*C := by
    apply mul_left_cancel₀ h4
    unfold C
    rw [pow_succ'] at hz
    linear_combination hq + hu - hz
  refine ⟨P*Q, ?_, ?_⟩
  · unfold Scaled
    rw [hp',hq']
    exact ⟨P*Q*C,by ring⟩
  · rw [map_mul,hP,hQ,←hu,map_pow,pow_two]

end FirstPrimes.BinarySync
