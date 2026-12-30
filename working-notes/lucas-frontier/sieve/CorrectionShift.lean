import CorrectionCRT

/-! A first difference replaces the primitive-root argument.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N M A S L R v q : ℕ} {u : ℕ → ℕ → ℕ}

lemma scaledSign (K : Type*) [Field K] [CharP K 2] (hl : 2<L) (ol : Odd L)
    (ov : Odd v) (t : ℕ) :
    W K (L*v) ((1+L*t)%(L*v)) = 1 + W K v (t%v) := by
  have hlt := Nat.mod_lt t ov.pos
  have h := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_succ] at h
  have eq : (1+L*t)%(L*v)=1+L*(t%v) := by
    rw [← Nat.add_mod_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (by omega)]
  have ones : (L:K) = 1 := by
    obtain ⟨k,rfl⟩ := ol
    simp [two_mul,CharTwo.add_self_eq_zero]
  rw [eq]
  unfold W
  have od := Nat.odd_iff.mp ov
  by_cases b : t%v ≤ v-t%v
  · have hh := Nat.mul_le_mul_left L (show t%v+t%v+1≤v by omega)
    rw [Nat.mul_succ,mul_add] at hh
    rw [min_eq_left b,min_eq_left (by omega),Nat.cast_add,Nat.cast_mul,ones,one_mul,Nat.cast_one]
  · have hh := Nat.mul_le_mul_left L (show v≤t%v+t%v by omega)
    rw [mul_add] at hh
    rw [min_eq_right (by omega),min_eq_right (by omega)]
    rw [show L*v-(1+L*(t%v)) = L*(v-t%v)-1 by rw [Nat.mul_sub]; omega]
    rw [Nat.cast_sub (by rw [Nat.mul_sub];omega),Nat.cast_mul,ones,one_mul,
      Nat.cast_one,sub_eq_add_neg,CharTwo.neg_eq,add_comm]

lemma unitStep (K : Type*) [Field K] [CharP K 2] (ov : Odd v) (t : ℕ) :
    W K v ((t+1)%v)+W K v (t%v) =
      1 + if v ∣ 2*t+1 then (1:K) else 0 := by
  have lt := Nat.mod_lt t ov.pos
  have od := Nat.odd_iff.mp ov
  have equiv : v ∣ 2*t+1 ↔ t%v=v/2 := by
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod,← Nat.mul_mod_mod, Nat.mod_add_mod]
    by_cases b : 2*(t%v)+1<v
    · rw [Nat.mod_eq_of_lt b]
      omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hw : W K v ((t+1)%v) = W K v (t%v+1) := by
    rw [← Nat.mod_add_mod]
    by_cases ht : t%v+1<v
    · rw [Nat.mod_eq_of_lt ht]
    · rw [show t%v+1=v by omega]; simp [W]
  simp only [hw,equiv,adjacent K ov lt]

lemma repeatedChange (K : Type*) [Field K] [CharP K 2] (hl : 2<L) (ol : Odd L)
    (or' : Odd R) (prime : q.Prime) (dq : q ∣ R) (t : ℕ)
    (pos : 0<S) (dt : R/q ∣ t) (qt : q ∣ 2*t+1) :
    let f := fun i => ∑ h ∈ (L*R*S).divisors, localBit K L (L*R) (1+L*i) h
    f (t+1)+f t + (f 1 + f 0) = 1 := by
  dsimp only
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  have aux (h : ℕ) :
      localBit K L (L*R) (1+L*(t+1)) h + localBit K L (L*R) (1+L*t) h +
      (localBit K L (L*R) (1+L*1) h + localBit K L (L*R) (1+L*0) h) =
      if h=L*q then 1 else 0 := by
    by_cases pass : L ∣ h ∧ h ∣ L*R
    · obtain ⟨⟨v,rfl⟩,hd⟩ := pass
      have hv := (Nat.mul_dvd_mul_iff_left (show 0<L by omega)).mp hd
      have ov := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr or').of_dvd_right hv)
      have step (i : ℕ) :
          localBit K L (L*R) (1+L*(i+1)) (L*v) + localBit K L (L*R) (1+L*i) (L*v) =
            1 + if v ∣ 2*i+1 then (1:K) else 0 := by
        simp only [localBit,dvd_mul_right,hd,and_self,if_true,scaledSign K hl ol ov]
        rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,unitStep K ov]
      have iff' : v ∣ 2*t+1 ↔ v=1 ∨ v=q := by
        constructor
        · intro de
          have hcp : v.Coprime (R/q) := by
            have g : t.Coprime (1+2*t) := (Nat.coprime_add_mul_right_right t 1 2).mpr (by simp)
            rw [add_comm] at g
            exact (g.symm.of_dvd_left de).of_dvd_right dt
          exact (Nat.dvd_prime prime).mp (hcp.dvd_of_dvd_mul_left
            (show v ∣ R/q*q by rwa [Nat.div_mul_cancel dq]))
        · rintro (rfl|rfl)
          · exact one_dvd _
          · exact qt
      rw [step t,step 0]
      have cancel : L*v=L*q ↔ v=q := Nat.mul_right_inj (by omega : L≠0)
      by_cases he : v=q
      · simp [qt,he,prime.ne_one,CharTwo.add_self_eq_zero]
      · simp [cancel,iff',he,CharTwo.add_self_eq_zero]
    · have hn : h≠L*q := by
        rintro rfl
        exact pass ⟨dvd_mul_right _ _,Nat.mul_dvd_mul_left L dq⟩
      simp [localBit,pass,hn]
  simp_rw [aux]
  rw [sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_left L dq).trans
    (dvd_mul_right _ _),mul_ne_zero (mul_ne_zero (by omega) or'.pos.ne') pos.ne'⟩)]

end FirstPrimes.Spacing
