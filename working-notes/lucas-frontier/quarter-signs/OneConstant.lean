import FixedCost
import GranvilleProof

open Real NumberField Module LucasContact OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Unbounded
noncomputable section
namespace Granville
variable {n m k : ℕ} {L : List ℕ} {P Q : ℤ}

lemma total_budget {K B : Type} [Field K] [NumberField K] [Field B] [NumberField B]
    [Algebra B K] (a : FieldData P Q m K) (hp : Admissible P Q) (s : Balanced n m k L)
    (fail : ¬SimpleWitness P Q n) {z : ℝ} (lo : 1 ≤ z) (small : log k ≤ 4*z) :
    2*(rad (a.g^k/a.z) + charge B K) ≤ 65/33*k*ht a.g + 69*z := by
  have slack : 33*((((L.map (fun p => k/p)).sum:ℕ):ℝ)+10) ≤ 32*k := by exact_mod_cast s.slack
  have he : 0 ≤ ht a.g := by linarith [a.hsmall]
  obtain ⟨lm,ln,ll⟩ := log_limits s lo small
  linarith only [a.raw_rad hp s.toParts fail,charge_le_disc B K,a.disc,
    mul_le_mul_of_nonneg_right slack he,lm,ln,ll,lo,
    log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma caps {z h C : ℝ} (s : Balanced n m k L) (lo : 1 ≤ z) (pow : z^8 = k)
    (base : 1/3 ≤ h) (gap : k*h ≤ 5200*(C+1)*z^2) :
    (n:ℝ)^3 ≤ 729*(15600*(C+1))^8 ∧ h ≤ 5200*(C+1) := by
  have hz : 0 < z := by linarith
  have h6 : z^6*h ≤ 5200*(C+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
    rwa [show z^6*h*z^2 = k*h by rw [←pow]; ring]
  have u : z^6 ≤ 15600*(C+1) := by
    linarith [mul_le_mul_of_nonneg_left base (show 0 ≤ z^6 by positivity)]
  have m9 : (m:ℝ) ≤ 9*k := by exact_mod_cast s.size
  have v : (n:ℝ) ≤ 9*z^16 := by
    rw [s.eq,Nat.cast_mul,show z^16 = (k:ℝ)*(k:ℝ) by rw [←pow]; ring,←mul_assoc]
    exact mul_le_mul_of_nonneg_right m9 (by positivity)
  refine ⟨?_,le_trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ lo)) h6⟩
  calc
    _ ≤ (9*z^16)^3 := pow_le_pow_left₀ (by positivity) v _
    _ = 729*(z^6)^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 8) (by norm_num)

/-- Use the same value of C at all indices, even for the height bound. -/
theorem single_box {C : ℝ} (input : FixedCost C) (hp : Admissible P Q)
    (lo : 30 < n) (bad : ¬NewPrime P Q n) :
    (n:ℝ)^3 ≤ 729*(15600*(C+1))^8 ∧
    |(P:ℝ)| ≤ 2*exp (5200*(C+1)) ∧ |(Q:ℝ)| ≤ exp (5200*(C+1)) ^ 2 := by
  have fail := mt (new_prime (P:=P) (Q:=Q) (n:=n) (by omega)) bad
  obtain ⟨m,k,L,s⟩ := balanced lo
  obtain ⟨z,hz,h8,small⟩ := eighth s.posK
  obtain ⟨K,i,j,a,span⟩ := with_span P Q hp m s.posM
  obtain ⟨B,deg,d,disc⟩ := cyclo_base s.posM a.primitive span
  have h := input.2 B K deg _ (div_ne_zero (pow_ne_zero k a.gne) (a.znz s.posM))
    (a.nz s.posM s.posK)
  rw [ht_twist _ _ s.posM a.zpow] at h
  have budget := total_budget (B:=B) a hp s fail hz small
  have bound := cyclo_cost s hz h8 (log_limits s hz small).1 B d disc
  obtain ⟨h1,h2⟩ := caps s hz h8 a.hsmall (cost_gap input.1 hz budget bound h)
  have ex := exp_le_exp.mpr h2
  exact ⟨h1,(a.coeff hp).1.trans (mul_le_mul_of_nonneg_left ex (by norm_num)),
    (a.coeff hp).2.trans (pow_le_pow_left₀ (exp_pos _).le ex 2)⟩

theorem uniform_box : ∃ C, FixedCost C ∧ ∀ P Q : ℤ, Admissible P Q →
    ∀ n : ℕ, 30 < n → ¬NewPrime P Q n →
    (n:ℝ)^3 ≤ 729*(15600*(C+1))^8 ∧
    |(P:ℝ)| ≤ 2*exp (5200*(C+1)) ∧ |(Q:ℝ)| ≤ exp (5200*(C+1)) ^ 2 := by
  obtain ⟨C,h⟩ := fixed_exists checked_input
  exact ⟨C,h,fun _ _ hp _ hn bad => single_box h hp hn bad⟩

#print axioms single_box
#print axioms uniform_box
end Granville
