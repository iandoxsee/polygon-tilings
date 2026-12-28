import FirstPrimes.SignAudit

/-! Two explicit tests of the sign law when the odd part is a power of 3. -/
namespace FirstPrimes.PowerSigns
open FirstPrimes.SignAudit Finset
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem count (l r : ℕ) :
    ((Ioc l r).filter (fun j => ¬3 ∣ j)).card + (r/3-l/3) = r-l := by
  have c : (Ioc (l/3) (r/3)).card = ((Ioc l r).filter (fun j => 3 ∣ j)).card := by
    refine card_bij (fun j _ => 3*j) ?_ ?_ ?_
    · simp only [mem_Ioc,mem_filter];intros;omega
    · intro i _ j _ e;dsimp at e;omega
    · simp only [mem_Ioc,mem_filter]
      rintro b ⟨h,⟨i,rfl⟩⟩
      exact ⟨i,by omega,rfl⟩
  have s := filter_card_add_filter_neg_card_eq_card (s:=Ioc l r) (fun j => 3 ∣ j)
  rw [← c,Nat.card_Ioc,Nat.card_Ioc] at s
  omega

theorem test {m : ℕ} (hm : 5<m) (o : Odd m) (div : 9 ∣ m) (no : ¬5 ∣ m)
    (co : ∀ j, m.Coprime j ↔ ¬3 ∣ j) (e : ZMod 2) : ¬ SignLaw m 1 3 e := by
  intro law
  have h : (0:ℤ) < m := by omega
  let s := (range m).filter (fun j => m.Coprime j ∧ m<6*j ∧ 2*j<m)
  have r : interval m (-1) = 0 := by
    have z : ∑ j ∈ s, (-1:ℤ)*↑j/↑m = -(s.card:ℤ) := by
      calc
        _ = ∑ _ ∈ s, (-1:ℤ) := by
          apply sum_congr rfl
          intro j hj
          obtain ⟨_,_,_,_⟩ := mem_filter.mp hj
          rw [Int.ediv_eq_iff_of_pos h];simp;omega
        _ = _ := by simp
    have eq : s = (Ioc (m/6) (m/2)).filter (fun j => ¬3 ∣ j) := by
      ext j
      simp only [s,mem_filter,mem_range,mem_Ioc,co]
      rw [Nat.odd_iff] at o
      omega
    unfold interval
    rw [z,eq,Int.cast_neg,neg_eq_zero,Int.cast_natCast,ZMod.natCast_eq_zero_iff]
    have := count (m/6) (m/2)
    rw [Nat.odd_iff] at o
    omega
  have t : interval m 5 = 1 := by
    have eq : s.filter (fun j => m<5*j ∧ 5*j≤2*m) =
        (Ioc (m/5) (2*m/5)).filter (fun j => ¬3 ∣ j) := by
      ext j
      simp only [s,mem_filter,mem_range,mem_Ioc,co]
      omega
    have z : interval m 5 = ∑ j ∈ s, if m<5*j ∧ 5*j≤2*m then (1:ZMod 2) else 0 := by
      unfold interval
      rw [Int.cast_sum]
      apply sum_congr rfl
      intro j hj
      obtain ⟨_,_,_,_⟩ := mem_filter.mp hj
      split
      · rw [(Int.ediv_eq_iff_of_pos h).mpr (show (1:ℤ)*m ≤ 5*j ∧ (5:ℤ)*j < 1*m+m by omega)]
        simp
      · by_cases b : 5*j<m
        · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)];simp
        · rw [(Int.ediv_eq_iff_of_pos h).mpr (show (2:ℤ)*m ≤ 5*j ∧ (5:ℤ)*j < 2*m+m by omega)]
          decide
    rw [z,sum_boole,eq]
    apply (ZMod.val_injective 2)
    rw [ZMod.val_natCast,ZMod.val_one]
    have := count (m/5) (2*m/5)
    rw [Nat.odd_iff] at o
    have h3 : 3 ∣ m := by omega
    have hr : m%30=3 ∨ m%30=9 ∨ m%30=21 ∨ m%30=27 := by
      have d : 3 ∣ m%30 := by omega
      have b : ¬5 ∣ m%30 := by omega
      have p : m%30%2=1 := by omega
      have q := Nat.mod_lt m (by decide : 0<30)
      clear * - d b p q
      generalize m%30 = x at *
      omega
    rcases hr with hr|hr|hr|hr <;> omega
  have nd : ¬(m:ℤ) ∣ 1 := by exact_mod_cast (show ¬m ∣ (1:ℕ) by simp;omega)
  have c : (5:ℕ).Coprime m := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr no
  have a := law 1 (-1) (by decide) nd (by decide) (by simp)
  have b := law 1 5 (by decide) nd (by decide) c
  rw [one_mul,r,zero_add,if_pos (by decide +kernel)] at a
  rw [one_mul,t,if_pos (by decide +kernel),a] at b
  exact one_ne_zero (add_right_cancel (b.trans (zero_add e).symm))

end FirstPrimes.PowerSigns
