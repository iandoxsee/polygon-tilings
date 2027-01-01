import Discard
import ChargeBound

open NumberField Real OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Unbounded
open LucasContact BoxSplit
noncomputable section
namespace Granville

lemma cap {h R D k B ε : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B) (he : 0 < ε)
    (small : ε ≤ 1) (loss : ε * (2*k) ≤ 1/2)
    (bound : 2*R ≤ (2*k-1)*h+B) (abc : k*h ≤ (1+ε)*R+D) :
    h ≤ 4*B+4*D := by
  linarith only [abc,mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ 1+ε),
    mul_le_mul_of_nonneg_right loss hh, mul_nonneg he.le hh, mul_le_mul_of_nonneg_right small hB]

lemma fixed_cost : cost 1 ℚ = 1 := by
  simp [cost,normalizedLogDiscriminant]

/-- The second constant is for relative degree at most 2N, fixed before
the coefficients. The same number field serves for all three estimates. -/
theorem bounded_height (abc : SharpHigherAbc) (N : ℕ) (hN : 0 < N) :
    ∃ H : ℝ, ∀ P Q, Admissible P Q → ∀ n : ℕ, 30 < n → n ≤ N →
      ¬SimpleWitness P Q n → |(P:ℝ)| ≤ 2*exp H ∧ |(Q:ℝ)| ≤ exp H ^ 2 := by
  let ε : ℝ := 1/(4*N)
  have N1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨D,hD,rel⟩ := relative abc he (by norm_num : (0:ℝ) < 1) (b := 2*N) (by omega)
  refine ⟨4*(12*N+5)+4*D,?_⟩
  intro P Q hp n lo hi fail
  obtain ⟨m,k,L,s⟩ := BoxSplit.all lo
  have mn : m ≤ n := Nat.le_of_dvd (by omega) ⟨k,s.eq⟩
  have kn : k ≤ n := Nat.le_of_dvd (by omega) ⟨m,by rw [s.eq,mul_comm]⟩
  obtain ⟨K,hK,hF,⟨a⟩⟩ := fields P Q hp m s.posM
  have deg := le_trans a.degree (Nat.mul_le_mul_left 2 (le_trans mn hi))
  have h := rel ℚ K deg _ (div_ne_zero (pow_ne_zero k a.gne) (a.znz s.posM)) (a.nz s.posM s.posK)
  rw [ht_twist _ _ s.posM a.zpow,fixed_cost,mul_one] at h
  have loss : ε*(2*k) ≤ 1/2 := by
    have t : (k:ℝ) ≤ N := by exact_mod_cast kn.trans hi
    unfold ε
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have small : ε ≤ 1 := by unfold ε; rw [div_le_iff₀ (by positivity)]; linarith
  have rad := a.box_rad hp s fail
  have dm := a.disc
  have ram := charge_rat K
  have lm : log (2*m:ℝ) ≤ 2*N := by
    have hm := s.posM
    linarith [log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2*m),
      show (m:ℝ) ≤ N by exact_mod_cast mn.trans hi]
  have ln : log (2*n:ℝ) ≤ 2*N := by
    linarith [log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2*n),
      show (n:ℝ) ≤ N by exact_mod_cast hi]
  have height := cap (B := 12*N+5) (le_trans (by norm_num) a.hsmall)
    (by positivity) he small loss (by
      linarith only [rad,dm,ram,lm,ln,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) h
  have ex := exp_le_exp.mpr height
  exact ⟨(a.coeff hp).1.trans (mul_le_mul_of_nonneg_left ex (by norm_num)),
    (a.coeff hp).2.trans (pow_le_pow_left₀ (exp_pos _).le ex 2)⟩

def Exceptions : Set (ℤ × ℤ × ℕ) :=
  {x | Admissible x.1 x.2.1 ∧ 30 < x.2.2 ∧ ¬ NewPrime x.1 x.2.1 x.2.2}

theorem finite_of_sharp (abc : SharpHigherAbc) : Exceptions.Finite := by
  obtain ⟨N,tail⟩ := new_of_sharp abc
  obtain ⟨H,box⟩ := bounded_height abc (N+1) (by omega)
  obtain ⟨M,hM⟩ := exists_nat_gt (max (2 * exp H) (exp H ^ 2))
  let I : Set ℤ := Set.Icc (-(M:ℤ)) (M:ℤ)
  have fi : I.Finite := Set.finite_Icc _ _
  apply (fi.prod (fi.prod (Set.finite_Iic (N+1)))).subset
  rintro ⟨P,Q,n⟩ ⟨hp,hn,bad⟩
  change Admissible P Q at hp
  change 30 < n at hn
  change ¬ NewPrime P Q n at bad
  have hi : n ≤ N+1 := by
    have := mt (tail P Q hp n) bad
    omega
  have fail := mt (new_prime (P:=P) (Q:=Q) (n:=n) (by omega)) bad
  obtain ⟨h1,h2⟩ := box P Q hp n hn hi fail
  have incl (x : ℤ) (hx : |(x:ℝ)| ≤ max (2 * exp H) (exp H ^ 2)) : x ∈ I := by
    have e : |x| ≤ (M:ℤ) := by exact_mod_cast hx.trans hM.le
    exact abs_le.mp e
  exact ⟨incl _ (h1.trans (le_max_left _ _)),incl _ (h2.trans (le_max_right _ _)),hi⟩

#print axioms bounded_height
#print axioms finite_of_sharp
end Granville

