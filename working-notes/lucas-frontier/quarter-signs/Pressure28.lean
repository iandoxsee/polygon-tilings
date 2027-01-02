import Margin28
import Slope28

noncomputable section
namespace Granville.Envelope
open Real LayerPrimitive LucasContact
open OAI.NumberTheory.ABC

variable {n : ℕ} {H : ℝ} {P Q : ℤ}

def scale (n : ℕ) := n.sqrt / 2 + 1

lemma expense (n : ℕ) :
    loss n (scale n) + 6 * log 2 ≤ 2.4 * (n.sqrt:ℝ) + 8.7 := by
  have a : (n.sqrt:ℝ)+1 ≤ 2*(scale n:ℝ) := by
    exact_mod_cast (show n.sqrt+1 ≤ 2*scale n by unfold scale; omega)
  have b : 2*(scale n:ℝ) ≤ (n.sqrt:ℝ)+2 := by
    exact_mod_cast (show 2*scale n ≤ n.sqrt+2 by unfold scale; omega)
  have m : 0 < (scale n:ℝ) := by unfold scale; positivity
  have c : (n:ℝ) < ((n.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have u : ((n:ℝ)-n.totient)/(2*scale n) ≤ (n.sqrt:ℝ)+1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (n.sqrt:ℝ)+1),c,
      Nat.cast_nonneg (α:=ℝ) n.totient]
  have t : log 2 ≤ 0.7 := by linarith [log_two_lt_d9]
  unfold loss
  linarith only [u,b,t,mul_le_mul_of_nonneg_left t m.le]

theorem surplus (hn : 30 < n) (floor : log 2 ≤ 2*log H)
    (wide : 10000 ≤ n ∨ 7 ≤ log H) :
    loss n (scale n) + 6 * log 2 ≤ (5*(n.totient:ℝ)/6-6)*log H := by
  apply (expense n).trans
  have t : (12:ℝ) ≤ n.totient := by exact_mod_cast phiTwelve hn
  have u : 0 ≤ 5*(n.totient:ℝ)/6-6 := by linarith
  rcases wide with w|w
  · have p : 0.345 ≤ log H := by linarith [log_two_gt_d9]
    have r : 9*(n.sqrt:ℝ) ≤ n.totient := by exact_mod_cast largeSlope w
    have s : (100:ℝ) ≤ n.sqrt := by exact_mod_cast (show 100 ≤ n.sqrt by
      apply Nat.le_sqrt'.mpr; exact w)
    linarith only [mul_le_mul_of_nonneg_left p u,r,s]
  have r : 5*(n.sqrt:ℝ) ≤ 3*n.totient := by exact_mod_cast allSlope hn
  linarith only [mul_le_mul_of_nonneg_left w u,t,r]

/-- Quantitative consequence of a failure. The proof uses no abc inequality. -/
theorem pressure (hp : Admissible P Q) (hn : 30 < n) (hf : ¬NewPrime P Q n)
    (wide : 10000 ≤ n ∨ 2 * exp 7 ≤ P.natAbs ∨ exp 7 ^ 2 ≤ Q.natAbs) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a+b=c ∧ a.Coprime b ∧ RationalTriple.fromLucas P Q n a b c ∧
      24*(n:ℝ)*(log c - log (radical (a*b*c))) ≥ n.totient*log c ∧
      24*(log c - log (radical (a*b*c))) ≥ n.totient * log 2 := by
  obtain ⟨a,b,c,H,pa,pb,s,co,kind,pr,qr,hl,_,h⟩ := margin hp hn hf
  have u : 10000 ≤ n ∨ 7 ≤ log H := by
    rcases wide with w|w|w
    · exact Or.inl w
    · exact Or.inr ((le_log_iff_exp_le (by linarith [exp_pos 7])).mpr (by linarith))
    have z := Nat.cast_nonneg (α:=ℝ) P.natAbs
    have p : 0 ≤ H := by linarith
    have t := (sq_le_sq₀ (exp_pos _).le p).mp (w.trans qr)
    exact Or.inr ((le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) t)).mpr t)
  obtain ⟨i,j⟩ := h (scale n) (by unfold scale; omega)
  have t := surplus hn hl u
  let G := log c - log (radical (a*b*c))
  have y : (n.totient:ℝ)*log H ≤ 12*G := by unfold G; linarith only [i,t]
  refine ⟨a,b,c,pa,pb,s,co,kind,?_,?_⟩
  · have g : (0:ℝ) ≤ n := by positivity
    have r : (n.totient:ℝ) ≤ n := by exact_mod_cast Nat.totient_le _
    by_cases big : 2*(n:ℝ)*log H ≤ log c
    · have major := mul_le_mul_of_nonneg_right (show (n.totient:ℝ) ≤ 6*n by linarith)
        (sub_nonneg.mpr big)
      have x : (n.totient:ℝ)*log H+3*(log c - 2*n*log H) ≤ 12*G := by
        unfold G
        linarith only [j,t,log_two_gt_d9]
      have v := mul_le_mul_of_nonneg_left x g
      unfold G at v
      linarith only [major,v]
    have l := mul_le_mul_of_nonneg_left (le_of_not_ge big) (Nat.cast_nonneg (α:=ℝ) n.totient)
    have v := mul_le_mul_of_nonneg_left y g
    unfold G at v
    linarith only [l,v]
  · unfold G at y
    linarith only [y,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n.totient)]

#print axioms pressure
end Granville.Envelope
