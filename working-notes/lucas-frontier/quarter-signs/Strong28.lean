import CoefficientBox
import Normal28

namespace Granville.RationalTriple
open OAI.NumberTheory.ABC.Effective LayerPrimitive
open LucasTwist ExceptionAudit

/-- The finite coefficient window also bounds every failure of exact multiplicity one. -/
theorem coefficients28 {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 30 < n)
    (fail : ¬NewPrime P Q n) :
    P.natAbs ≤ 2*volume n ∧ Q.natAbs ≤ volume n ^ 2 := by
  obtain ⟨r,t,H,hs,hq,h1,hr,ht,hP,hQ,hd,hv,hu,hc⟩ := arch hp hn
  have ho := old_bound hp hn r t hs hq H h1 hr ht
  obtain ⟨a,b,c,pa,pb,s,co,rad,l,u⟩ := bridge28 hp hn fail
  obtain ⟨ep,es,fit,eq⟩ := schedule hn
  have grow (v q d o u : ℕ) :
      (2*v*q*d)^2 * (o*u) ≤ (4*v*q*d)^2 * (o*n*u) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))) _)
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
  have bound := cap hn h1 ep es fit pa pb s co (hc c l u)
    (budget hn h1 hv hQ hd hu ho (rad.trans (grow _ _ _ _ _)))
  rw [eq] at bound
  constructor
  · exact_mod_cast hP.trans (mul_le_mul_of_nonneg_left bound (by norm_num))
  · exact_mod_cast hQ.trans (pow_le_pow_left₀ (by linarith : 0 ≤ H) bound 2)

#print axioms coefficients28
end Granville.RationalTriple
