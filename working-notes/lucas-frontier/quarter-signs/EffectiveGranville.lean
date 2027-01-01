import ArchProfile
import GroupedIdeals
import JoinFactors
import HeightWindow

noncomputable section
namespace Granville
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC.Rational

set_option maxHeartbeats 2000000 in
theorem targetConstruction : TargetConstruction := by
  classical
  intro P Q hp m k hm hk K iK nK a span p hh _ _ heps hr
  obtain ⟨b,coe,add,cop⟩ := a.integral_twist hp hm k
  have an (i) : (b i:K) ≠ 0 := by rw [coe]; exact (a.twisted_facts hp hm hk).1 i
  have nz (i) : b i ≠ 0 := by
    intro h
    apply an i
    simp [h]
  have size (i) (v : InfinitePlace K) : log (v (b i:K)) ≤ p.H+1 := by
    apply (log_le_iff_le_exp (show 0 < v (b i:K) from v.val.pos (an i))).mpr
    have mx := a.twisted_balance (k := k) hp hm v
    rw [← hh, ← coe 0, ← coe 1] at mx
    have u := (le_max_left _ _).trans_eq mx
    have w := (le_max_right _ _).trans_eq mx
    have up : exp p.H ≤ exp (p.H+1) := exp_le_exp.mpr (by linarith)
    fin_cases i
    · exact u.trans up
    · exact w.trans up
    · change v (b 2:K) ≤ _
      rw [← add, RingOfIntegers.coe_eq_algebraMap, map_add, exp_add]
      apply (v.val.add_le _ _).trans
      apply (add_le_add u w).trans
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left (by linarith only [exp_one_gt_d9]) (exp_pos _).le
  have hE : 300 ≤ p.par.E := by
    change 300 ≤ ⌈3/p.eps⌉₊
    rw [heps]
    exact Nat.cast_le (α := ℝ) |>.mp (le_trans (by norm_num) (Nat.le_ceil _))
  let x : Fin p.par.E := ⟨299, hE⟩
  obtain ⟨I,hi,eq,mass⟩ := groupedIdeals b nz add cop hE
  choose B L pos bound total rows cols cap high using
    fun i => archProfile (b i) (an i) (size i) (I i) (hi i) (eq i) x
  let d : ℝ := Module.finrank ℚ K
  let F := 1 + ht a.g + log d
  have hd : 1 ≤ d := by unfold d; exact_mod_cast Module.finrank_pos
  have hf : 1 ≤ F := by unfold F; linarith only [a.hsmall,log_nonneg hd]
  obtain ⟨D,f,dp,ds,mem,id,fit⟩ := joinFactors b an I hi eq L rows cols hf
    (discr_tight a hp hm span) (by omega)
  refine ⟨⟨D,dp,100*(p.par.E:ℝ)^2*d*F,ds,(lucasBoxes a hp hm span p hr).1,
    B,pos,bound,total,f,?_,?_,x,le_rfl,?_,?_⟩⟩
  · intro i
    rw [id,coe]
  · intro i j v
    exact (fit i j v).trans (exp_le_exp.mpr (add_le_add_left (cap i j v) _))
  · intro v i
    apply (fit i x v).trans
    rw [high,coe, exp_le_exp]
    change B i x - _ + 100*(p.par.E:ℝ)^2*d*F ≤ _
    exact (sub_add_eq_add_sub _ _ _).le
  · rw [← (show (fun i => (b i:K)) = a.twisted k from funext coe)]
    exact mass f mem

#print axioms targetConstruction

/-- Explicit uniform cutoff, independent of P and Q. -/
theorem effectiveGranville (P Q : ℤ) (hp : Admissible P Q) (n : ℕ)
    (hn : horizon (digits (2^5800)) ≤ n) : NewPrime P Q n :=
  uniform_of_target targetConstruction P Q hp n hn

#print axioms effectiveGranville
end Granville
