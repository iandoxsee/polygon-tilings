import Real32

namespace Granville.Real32
open Rigidity29 Audit28 ExceptionAudit
set_option maxHeartbeats 1000000
variable {P Q : ℤ} {n : ℕ}

lemma high_degree {d : ℕ} (hn : 256 ≤ n) (he : n.totient = 2*d) :
    64*n < 2^(d-4) := by
  have sixth := Envelope.sixth n (by omega)
  rw [he] at sixth
  have big : 20 ≤ d := by
    by_contra! sm
    have l := Nat.pow_le_pow_left hn 5
    have r := Nat.pow_le_pow_left (show 2*d ≤ 38 by omega) 6
    omega
  have dn : n ≤ d^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    apply Nat.le_of_mul_le_mul_left _ (show 0<n^2 by positivity)
    have q := Nat.mul_le_mul_right (d^6)
      ((by decide : 8192 ≤ 256^2).trans (Nat.pow_le_pow_left hn 2))
    rw [← pow_add,← pow_mul]
    rw [mul_pow] at sixth
    change n^5 ≤ n^2*d^6
    omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 64 dn) ?_
  clear dn he sixth
  induction d, big using Nat.le_induction with
  | base => decide
  | succ d ge ih =>
    rw [show d+1-4=d-4+1 by omega, pow_succ (2:ℕ)]
    nlinarith

lemma scale_bounds (hp : Admissible P Q) (real : 4*Q<P^2) :
    2 ≤ scale P Q ∧ B P Q ≤ scale P Q := by
  have q : 1 ≤ |(Q:ℝ)| := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast (show 1 ≤ Q.natAbs from Int.natAbs_pos.mpr hp.2.1)
  unfold scale B
  split
  next pos =>
    have d : (1:ℝ) ≤ (P:ℝ)^2-4*Q := by
      exact_mod_cast (show 1 ≤ P^2-4*Q by omega)
    rw [abs_of_pos (show 0<(Q:ℝ) by exact_mod_cast pos)] at *
    exact ⟨by linarith,max_le (by linarith) (by linarith)⟩
  next =>
    have u : (1:ℝ) ≤ (P:ℝ)^2 := by
      exact_mod_cast (show 1 ≤ P^2 by have := sq_pos_of_ne_zero hp.1; omega)
    exact ⟨by linarith,max_le (by linarith) (by linarith)⟩

theorem tiny (hp : Admissible P Q) (hn : 30<n) (real : 4*Q<P^2)
    (sm : (payload P Q n:ℝ) ≤ 64*B P Q^4) :
    n < 256 ∧ scale P Q < 128 := by
  obtain ⟨d,hd⟩ := Nat.totient_even (by omega : 2<n)
  have he : n.totient = 2*d := by omega
  have ge : 6 ≤ d := by have := phiTwelve hn; omega
  obtain ⟨a,b⟩ := scale_bounds hp real
  have h : 0 < scale P Q := by linarith
  have top : scale P Q ^ d ≤ (last P Q n : ℝ) := by
    have s := real_layer hp hn real
    rw [he,mul_comm 2, pow_mul] at s
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2≠0)).mp s
  have cost : scale P Q ^(d-4) ≤ 64*(n:ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos h 4)
    rw [← pow_add,Nat.sub_add_cancel (by omega : 4≤d)]
    refine top.trans ?_
    have y : (last P Q n:ℝ) ≤ n*(payload P Q n:ℝ) := by
      have g := Nat.le_of_dvd (show 0<n by omega) (Nat.gcd_dvd_left n (last P Q n))
      exact_mod_cast le_trans (Audit27.split n (last P Q n)).le (Nat.mul_le_mul_right _ g)
    have v := pow_le_pow_left₀ (show 0≤B P Q from zero_le_one.trans (B_ge hp)) b 4
    nlinarith only [y, mul_le_mul_of_nonneg_left (sm.trans
      (mul_le_mul_of_nonneg_left v (by norm_num))) (Nat.cast_nonneg n)]
  have small : n < 256 := by
    by_contra! no
    have l := (pow_le_pow_left₀ (by norm_num) a (d-4)).trans cost
    exact (not_le.mpr (high_degree no he)) (by exact_mod_cast l)
  refine ⟨small,?_⟩
  have low := (pow_le_pow_right₀ (by linarith : 1 ≤ scale P Q)
    (by omega : 2 ≤ d-4)).trans cost
  have : (n:ℝ)<256 := by exact_mod_cast small
  nlinarith

#print axioms tiny
end Granville.Real32
