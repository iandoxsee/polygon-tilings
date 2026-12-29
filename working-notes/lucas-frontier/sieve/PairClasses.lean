import PairJumps
namespace FirstPrimes.PairSpan
open Finset
variable {p s j t : ℕ}

/-- All column classes occur except possibly the last one for twins at shift 2. -/
theorem available (hp : 2<p) (lt : p+2≤s) (op : Odd p) (ht : Shifts p s t)
    (hj : j<p) (ok : s=p+2 → t=2 → j<p-1) :
    ∃ y, Allowed s p t y ∧ p*y/s=j := by
  have bound (y : ℕ) (lo : j*s ≤ p*y) (hi : p*y < (j+1)*s) :
      y<s ∧ p*y/s=j := by
    have e := Nat.mul_le_mul_right s hj
    have e' : p*y < p*s := lt_of_lt_of_le hi e
    exact ⟨Nat.lt_of_mul_lt_mul_left e',Nat.div_eq_of_lt_le lo hi⟩
  by_cases z : j=0
  · subst j
    by_cases tt : t=0
    · refine ⟨1,⟨by omega,?_⟩,by rw [mul_one,Nat.div_eq_of_lt (by omega)]⟩
      rw [mul_one,tt]
      intro e
      have := e.eq_of_lt_of_lt (by omega) (by omega)
      omega
    refine ⟨0,⟨by omega,?_⟩,by simp⟩
    rw [mul_zero]
    intro e
    rcases ht with a|a|a
    · contradiction
    · rw [a] at e
      have := e.eq_of_lt_of_lt (by omega) (by omega)
      omega
    · have u : 0+2 ≡ 0 [MOD s] := (e.add_right 2).trans (by
        rw [a];exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left s p))
      have := u.eq_of_lt_of_lt (by omega) (by omega)
      omega
  let y := j*s/p+1
  have r := Nat.mod_lt (j*s) (by omega : 0<p)
  have de := Nat.mod_add_div (j*s) p
  have ey : p*y=p*(j*s/p)+p := Nat.mul_succ _ _
  have lo : j*s < p*y := by omega
  have hi : p*y ≤ j*s+p := by omega
  have base := bound y lo.le (by rw [Nat.succ_mul];omega)
  by_cases bad : p*y ≡ t [MOD s]
  · let b := p*y-j*s
    have bl : 0<b := by unfold b;omega
    have bh : b≤p := by unfold b;omega
    have eq : p*y=j*s+b := by unfold b;omega
    have be : b ≡ t [MOD s] := by
      rw [eq,add_comm] at bad
      exact (show b ≡ b+j*s [MOD s] from (Nat.add_mul_mod_self_right _ _ _).symm).trans bad
    have pos : b=2 ∧ t=2 := by
      rcases ht with a|a|a
      · rw [a] at be
        have := be.eq_of_lt_of_lt (by omega) (by omega)
        omega
      · rw [a] at be
        exact ⟨be.eq_of_lt_of_lt (by omega) (by omega),a⟩
      · have u : b+2 ≡ 0 [MOD s] := (be.add_right 2).trans (by
          rw [a];exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left s p))
        have dv := Nat.modEq_zero_iff_dvd.mp u
        have ge := Nat.le_of_dvd (by omega : 0<b+2) dv
        have bp : b=p := by omega
        have pp : p ∣ 2*j := by
          have d : p ∣ p*y := dvd_mul_right _ _
          rw [eq,bp,show s=p+2 by omega,mul_add,mul_comm j 2] at d
          exact (Nat.dvd_add_right (dvd_mul_left p j)).mp ((Nat.dvd_add_left (dvd_refl p)).mp d)
        have pj := (Nat.coprime_two_left.mpr op).symm.dvd_of_dvd_mul_left pp
        have := Nat.le_of_dvd (by omega : 0<j) pj
        omega
    have more : p+2<s := by
      by_contra h
      have twin : s=p+2 := by omega
      have use := ok twin pos.2
      have d : p ∣ p*y := dvd_mul_right _ _
      rw [eq,twin,mul_add,pos.1,add_assoc,mul_comm j 2,← Nat.mul_succ] at d
      have pj := (Nat.coprime_two_left.mpr op).symm.dvd_of_dvd_mul_left
        ((Nat.dvd_add_right (dvd_mul_left p j)).mp d)
      have := Nat.le_of_dvd (by omega : 0<j+1) pj
      omega
    have next := bound (y+1) (by rw [Nat.mul_succ];omega)
      (by rw [Nat.mul_succ,Nat.succ_mul];omega)
    refine ⟨y+1,⟨next.1,?_⟩,next.2⟩
    intro e
    rw [Nat.mul_succ] at e
    have g := Nat.ModEq.add_left_cancel bad (show p*y+p ≡ t+0 [MOD s] by simpa using e)
    have := g.eq_of_lt_of_lt (by omega) (by omega)
    omega
  exact ⟨y,⟨base.1,bad⟩,base.2⟩

#print axioms available

/-- Row independence over F₂ for all three shifts. Every nonempty subset
of the allowed rows has nonzero sum on some allowed column. -/
theorem full_rank (hp : 2<p) (lt : p+2≤s) (op : Odd p) (os : Odd s)
    (co : s.Coprime p) (ht : Shifts p s t) (C : Bit) (normal : t=2 → C=0)
    (I : Finset ℕ) (ne : I.Nonempty) (active : ∀ i ∈ I, Allowed p s t i)
    (z : ℕ → ℕ → ℕ)
    (coord : ∀ i ∈ I, ∀ y, Allowed s p t y → 2*z i y ≡ s*i+p*y [MOD p*s]) :
    ¬ ∀ y, Allowed s p t y → (∑ i ∈ I, (sig p s (z i y)+C))=0 := by
  intro relation
  let F := fun i => weight p s i+C
  have line (j : ℕ) (hj : j<p) (ok : s=p+2 → t=2 → j<p-1) :
      (∑ i ∈ I, column p F j i)=0 := by
    obtain ⟨y,hy,eq⟩ := available hp lt op ht hj ok
    rw [← relation y hy]
    apply sum_congr rfl
    intro i hi
    have il := (active i hi).1
    rw [target_table op os il hy.1 (coord i hi y hy),floor_weight op os i il,
      compress (by omega : 0<s),eq,column]
    unfold F
    ring
  by_cases twin : s=p+2 ∧ t=2
  · have bound (i : ℕ) (hi : i ∈ I) : i<p ∧ i≠1 := by
      refine ⟨(active i hi).1,?_⟩
      intro e
      apply (active i hi).2
      rw [e,mul_one,twin.1,twin.2,add_comm]
      exact Nat.add_mod_right _ _
    apply twin_rank hp op os co twin.1 I ne bound
    intro j hj
    simpa [F,normal twin.2] using line j (by omega) (by intros;omega)
  · let x := (inv p s*t)%p
    have xl : x<p := Nat.mod_lt _ (by omega)
    have miss : x ∉ I := by
      intro h
      apply (active x h).2
      have g := (inv_spec (by omega : 1<p) co).2.mul_right t
      rw [mul_comm _ s,mul_assoc,one_mul] at g
      exact ((Nat.mod_modEq _ _).mul_left s).trans g
    have sub : I ⊆ (range p).erase x :=
      fun i hi => mem_erase.mpr ⟨fun e => miss (e ▸ hi),mem_range.mpr (active i hi).1⟩
    have size := card_le_card sub
    rw [card_erase_of_mem (mem_range.mpr xl),card_range] at size
    apply compressed_rank op F I (by omega) ne (fun i h => (active i h).1)
    exact fun j hj => line j hj (fun a b => (twin ⟨a,b⟩).elim)

#print axioms full_rank
end FirstPrimes.PairSpan
