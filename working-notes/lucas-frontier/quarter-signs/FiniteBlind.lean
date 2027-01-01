import PairLeaves
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

lemma findCycle [Fact l.Prime] (a b : ZMod l) (nb : b ≠ 0) :
    ∃ d, 0 < d ∧ d ≤ l*l ∧ runPair a b (0+d) = runPair a b 0 := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (l*l+1) => runPair a b i.val)
    (by rw [Fintype.card_prod,ZMod.card,Fintype.card_fin];omega)
  have back (x d : ℕ) (h : runPair a b x = runPair a b (x+d)) :
      runPair a b (0+d) = runPair a b 0 := by
    induction x with
    | zero => exact h.symm
    | succ x ih =>
      rw [Nat.succ_add,runPair,runPair] at h
      apply ih
      simp only [Prod.mk.injEq] at h
      apply Prod.ext _ h.1
      have f := h.2
      rw [h.1] at f
      exact mul_left_cancel₀ nb (sub_right_inj.mp f)
  have v : i.val ≠ j.val := mt Fin.ext ne
  rcases lt_or_gt_of_ne v with e|e
  · exact ⟨j.val-i.val,by omega,by omega,back i.val _ (by rw [Nat.add_sub_of_le e.le];exact eq)⟩
  · exact ⟨i.val-j.val,by omega,by omega,back j.val _ (by rw [Nat.add_sub_of_le e.le];exact eq.symm)⟩

lemma blindTerm (hp : Admissible P Q) (pr : Nat.Prime l) (hi : l ≤ n)
    (e : q = 1+(n*n).factorial*r) : (U P Q q:ZMod l) = 1 := by
  let _ : Fact l.Prime := ⟨pr⟩
  have div (d : ℕ) (p : 0<d) (h : d ≤ l*l) : d ∣ (n*n).factorial*r :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial p (h.trans (Nat.mul_le_mul hi hi))) _
  rw [e,add_comm 1]
  by_cases h : (Q:ZMod l)=0
  · have a : (P:ZMod l) ≠ 0 := fun t => admissibleCp hp l (Nat.prime_def.mp pr)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have pl := pr.two_le
    obtain ⟨j,t⟩ := div (l-1) (by omega) ((Nat.sub_le l 1).trans (Nat.le_mul_of_pos_right _ pr.pos))
    rw [zeroBase h,t,pow_mul,ZMod.pow_card_sub_one_eq_one a,one_pow]
  obtain ⟨d,p,le,u⟩ := findCycle (P:ZMod l) Q h
  obtain ⟨j,t⟩ := div d p le
  have step (k : ℕ) : runPair (P:ZMod l) Q (d*k) = runPair (P:ZMod l) Q 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have f := runPeriod u (d*k)
      rw [zero_add] at f
      rw [Nat.mul_succ,f,ih]
  have z := step j
  rw [←t,runPair_eq,runPair] at z
  exact congrArg Prod.snd z

/-- All bounded prime tests of the ordinary square are simultaneously
    inconclusive on a common progression, including every sampled axis. -/
theorem finiteBlind (hp : Admissible P Q) (hw : 0<w) (pr : Nat.Prime l)
    (hi : l ≤ n) (pos : ∀ j ∈ s, 0<j) (e : q = 1+(n*n).factorial*r) :
    (face P Q q w s:ZMod l) = 1 := by
  induction s generalizing w with
  | nil => rw [face]; exact blindTerm (powerPair hp hw).1 pr hi e
  | cons j s ih =>
    have ps := fun i (h : i ∈ s) => pos i (by simp [h])
    rw [face,Int.cast_mul,ih hw ps,ih (Nat.mul_pos hw (pos j (by simp))) ps,one_mul]

#print axioms finiteBlind
end Granville
