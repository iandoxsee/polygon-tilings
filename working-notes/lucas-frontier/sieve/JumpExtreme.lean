import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- Real positions in the lifted jump identity of divisors.md. The main
   hypothesis gives a partner to every original jump. If two correction
   points occur, zero must itself have an original partner. -/
namespace JumpExtreme

theorem unique (M u : ℝ) (d i j : ℕ) (hm : M ≠ 0) (hu : u ≤ M)
    (hi : 1 ≤ i) (hd : i ≤ d)
    (eq : (u-j)/i = if 0 < M then M else M/d) :
    u = M ∧ i = (if 0 < M then 1 else d) ∧ j = 0 := by
  have i1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  have id : (i:ℝ) ≤ d := by exact_mod_cast hd
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have ip : (0:ℝ) < i := by linarith
  by_cases pos : 0 < M
  · rw [if_pos pos, div_eq_iff ip.ne'] at eq
    rw [if_pos pos]
    have iu : (i:ℝ) ≤ 1 := by nlinarith
    have ii : i = 1 := by exact_mod_cast (le_antisymm iu i1)
    subst i
    simp only [Nat.cast_one,mul_one] at eq
    have jj : (j:ℝ) = 0 := by linarith
    exact ⟨by linarith,rfl,by exact_mod_cast jj⟩
  · have neg : M < 0 := lt_of_le_of_ne (not_lt.mp pos) hm
    have dp : (0:ℝ) < d := by linarith
    rw [if_neg pos, div_eq_div_iff ip.ne' dp.ne'] at eq
    rw [if_neg pos]
    have di : (d:ℝ) ≤ i := by
      by_contra! lt
      have h1 := mul_le_mul_of_nonneg_right (show u-(j:ℝ) ≤ M by linarith) dp.le
      have h2 := mul_lt_mul_of_neg_left lt neg
      nlinarith
    have ii : i = d := by exact_mod_cast (le_antisymm id di)
    subst i
    have same : u - (j:ℝ) = M := by
      apply mul_right_cancel₀ dp.ne'
      linarith
    have jj : (j:ℝ) = 0 := by linarith
    exact ⟨by linarith,rfl,by exact_mod_cast jj⟩

theorem impossible (M : ℝ) (d : ℕ) (correction : Prop)
    (hm : M ≠ 0) (hd : 1 ≤ d)
    (zero : correction → ∃ (u : ℝ) (i j : ℕ), u ≤ M ∧ 1 ≤ i ∧ (u-j)/i = 0)
    (paired : ∀ i : ℕ, 1 ≤ i → i ≤ d →
      (correction ∧ (M/i = 0 ∨ M/i = -1)) ∨
      ∃ (u : ℝ) (k j : ℕ), u ≤ M ∧ 1 ≤ k ∧ k ≤ d ∧
        (u ≠ M ∨ k ≠ i ∨ j ≠ 0) ∧ (u-j)/k = M/i) : False := by
  let i := if 0 < M then 1 else d
  have hi : 1 ≤ i := by unfold i; split <;> omega
  have hid : i ≤ d := by unfold i; split <;> omega
  rcases paired i hi hid with ⟨co,eq⟩ | ⟨u,k,j,hu,hk,hkd,ne,eq⟩
  · obtain ⟨u,a,b,hu,ha,ez⟩ := zero co
    have ap : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    rw [div_eq_zero_iff] at ez
    have ub := ez.resolve_right ap.ne'
    have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
    have mp : 0 < M := by rcases hm.lt_or_gt with hn|hp <;> linarith
    have ip : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have gt := div_pos mp ip
    rcases eq with ee|ee <;> linarith
  · have main : M/i = if 0 < M then M else M/d := by
      by_cases pos : 0 < M <;> simp [i,pos]
    obtain ⟨e1,e2,e3⟩ := unique M u d k j hm hu hk hkd (eq.trans main)
    exact ne.elim (fun h => h e1) (fun h => h.elim (fun z => z e2) (fun z => z e3))

#print axioms impossible
end JumpExtreme
