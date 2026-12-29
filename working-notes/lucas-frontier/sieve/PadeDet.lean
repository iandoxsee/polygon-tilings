import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! A finite Taylor polynomial G through degree m suffices to certify that
two adjacent Padé pairs cannot share a value at a nonzero argument. -/
namespace FirstPrimes.PadeDet
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R]
variable {A B L D G : R[X]} {m : ℕ}

/-- The larger pair matches through m and the smaller first fails at m.
The multiplier of the determinant is explicit. -/
theorem determinant (large : ∀ i ≤ m, (A-B*G).coeff i = 0)
    (small : ∀ i < m, (L-D*G).coeff i = 0)
    (degree : (A*D-L*B).natDegree ≤ m) :
    A*D-L*B = X^m*C (-((L-D*G).coeff m * B.coeff 0)) := by
  obtain ⟨U,hU⟩ := X_pow_dvd_iff.mpr
    (show ∀ i < m+1, (A-B*G).coeff i = 0 from fun i h => large i (by omega))
  obtain ⟨V,hV⟩ := X_pow_dvd_iff.mpr small
  let W := X*U*D - V*B
  have he : A*D-L*B = X^m*W := by
    calc
      _ = (A-B*G)*D - (L-D*G)*B := by ring
      _ = _ := by rw [hU,hV,pow_succ]; unfold W; ring
  have hd : W.natDegree = 0 := by
    by_cases hz : W = 0
    · simp [hz]
    rw [he,natDegree_mul (pow_ne_zero m X_ne_zero) hz,natDegree_X_pow] at degree
    omega
  have hc : W.coeff 0 = -((L-D*G).coeff m * B.coeff 0) := by
    rw [hV,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]
    unfold W
    simp only [coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_X,zero_mul,zero_sub]
  rw [he,eq_C_of_natDegree_eq_zero hd,hc]

theorem incompatible {S : Type*} [CommRing S] [IsDomain S] (f : R →+* S)
    (hf : Function.Injective f) (x y : S) (hx : x ≠ 0)
    (large : ∀ i ≤ m, (A-B*G).coeff i = 0)
    (small : ∀ i < m, (L-D*G).coeff i = 0)
    (exactOrder : (L-D*G).coeff m ≠ 0) (constant : B.coeff 0 ≠ 0)
    (deg₁ : A.natDegree + D.natDegree ≤ m)
    (deg₂ : L.natDegree + B.natDegree ≤ m)
    (first : A.eval₂ f x = y*B.eval₂ f x)
    (second : L.eval₂ f x = y*D.eval₂ f x) : False := by
  have degree := (natDegree_sub_le (A*D) (L*B)).trans
    (max_le (natDegree_mul_le.trans deg₁) (natDegree_mul_le.trans deg₂))
  have h := congrArg (eval₂ f x) (determinant large small degree)
  simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,first,second] at h
  have hz : x^m * f (-((L-D*G).coeff m * B.coeff 0)) = 0 := by
    rw [← h]
    ring
  exact (neg_ne_zero.mpr (mul_ne_zero exactOrder constant))
    (hf ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero m hx) |>.trans (map_zero f).symm))

end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.determinant
#print axioms FirstPrimes.PadeDet.incompatible
