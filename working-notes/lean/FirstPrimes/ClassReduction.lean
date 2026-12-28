import FirstPrimes.IntervalConstant

namespace FirstPrimes.ClassReduction
open FirstPrimes.LeafParity FirstPrimes.ResidueMoves FirstPrimes.FourTerm FirstPrimes.NormalizePair
open FirstPrimes.TransferBits FirstPrimes.FloorBoundary FirstPrimes.VanishingBridge

variable {k : ℕ} {ps : List ℕ}

def Constant (k : ℕ) := ∀ s t : ℤ, Odd s → Odd t → s%3 ≠ 0 → t%3 ≠ 0 →
  ¬ (k:ℤ) ∣ s → ¬ (k:ℤ) ∣ t → s.natAbs.gcd k = t.natAbs.gcd k → J k s = J k t

theorem representative (odd : Odd k) (div : 3 ∣ k) (x : ℤ) (h : x%3 ≠ 0) :
    ∃ t : ℤ, Odd t ∧ t%3 ≠ 0 ∧ x ≡ t [ZMOD (k:ℤ)] := by
  obtain ⟨m,hm⟩ := odd
  by_cases a : x%2=1
  · exact ⟨x,⟨x/2,by omega⟩,h,Int.ModEq.refl _⟩
  exact ⟨x+k,⟨(x+k)/2,by omega⟩,by omega,by simp [Int.ModEq]⟩

theorem paired_value (l : Level k ps) (up : Level (3*k) ps) (div : 3 ∣ k)
    (full : Full (3*k) ps) (x : ℤ) (o : Odd x) (hx : x%3 ≠ 0) :
    compareThree k ps x 1 = J (3*k) x := by
  have nd : ¬ (↑(3*k:ℕ):ℤ) ∣ x := fun d => hx (Int.dvd_iff_emod_eq_zero.mp
    (dvd_trans (by push_cast;exact dvd_mul_right _ _) d))
  rw [compare_value l up div _ hx,formula up full hx o nd,
    ← compare_value l up div 1 (by decide),compareThree,diagonal up,diagonal l,zero_add,add_zero]

theorem paired (l : Level k ps) (up : Level (3*k) ps) (div : 3 ∣ k)
    (cover : Covers (3*k) ps) (full : Full (3*k) ps) (sign : Constant (3*k))
    (x y : ℤ) (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) : compareThree k ps x y = 0 := by
  apply paired_zero l up div cover _ x y hx hy
  intro s t hs ht e
  obtain ⟨a,oa,ha,ea⟩ := representative up.odd (dvd_mul_right _ _) s hs
  obtain ⟨b,ob,hb,eb⟩ := representative up.odd (dvd_mul_right _ _) t ht
  have act := both l up cover
  rw [← compare_value l up div s hs,← compare_value l up div t ht,
    act.eq ea (Int.ModEq.refl _),act.eq eb (Int.ModEq.refl _),
    paired_value l up div full _ oa ha,paired_value l up div full _ ob hb]
  apply sign _ _ oa ob ha hb
  · exact fun d => ha (Int.dvd_iff_emod_eq_zero.mp
      (dvd_trans (by push_cast;exact dvd_mul_right _ _) d))
  · exact fun d => hb (Int.dvd_iff_emod_eq_zero.mp
      (dvd_trans (by push_cast;exact dvd_mul_right _ _) d))
  · rwa [gcd_eq ea,gcd_eq eb] at e

theorem adjoined_value (l : Level k ps) (no : ¬ 3 ∣ k) (full : Full k ps)
    (x : ℤ) (o : Odd x) (hx : x%3 ≠ 0) (nd : ¬ (k:ℤ) ∣ x) :
    addThree k ps x 3 = J k x := by
  rw [add_value l no _ hx,formula l full hx o nd,IntervalConstant.zero l no,add_zero]

theorem adjoined_class (l : Level k ps) (up : Level (3*k) (3::ps))
    (no : ¬ 3 ∣ k) (full : Full k ps) (sign : Constant k)
    (s t : ℤ) (hs : s%3 ≠ 0) (ht : t%3 ≠ 0) (e : s.natAbs.gcd k = t.natAbs.gcd k) :
    addThree k ps s 3 = addThree k ps t 3 := by
  by_cases h : (k:ℤ) ∣ s
  · have h' : (k:ℤ) ∣ t := by
      rw [Int.natCast_dvd,← Nat.gcd_eq_right_iff_dvd,← e,Nat.gcd_eq_right_iff_dvd]
      exact Int.natCast_dvd.mp h
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := h'
    have ab : 3 ∣ b-a ∨ 3 ∣ b+a := by
      have ha : ¬ 3 ∣ a := fun d => hs (Int.dvd_iff_emod_eq_zero.mp (dvd_mul_of_dvd_right d _))
      have hb : ¬ 3 ∣ b := fun d => ht (Int.dvd_iff_emod_eq_zero.mp (dvd_mul_of_dvd_right d _))
      by_cases he : b%3 = a%3
      · exact Or.inl ⟨b/3-a/3,by omega⟩
      · exact Or.inr ⟨b/3+a/3+1,by omega⟩
    rcases ab with ⟨c,hc⟩|⟨c,hc⟩
    · apply respect up _ (Int.ModEq.refl _)
      rw [Int.modEq_iff_dvd,← mul_sub,hc]
      exact ⟨c,by push_cast;ring⟩
    · unfold addThree
      rw [← (laws up).neg]
      apply respect up _ (Int.ModEq.refl _)
      rw [Int.modEq_iff_dvd,sub_neg_eq_add,← mul_add,hc]
      exact ⟨c,by push_cast;ring⟩
  obtain ⟨a,oa,ha,ea⟩ := representative up.odd (dvd_mul_right _ _) s hs
  obtain ⟨b,ob,hb,eb⟩ := representative up.odd (dvd_mul_right _ _) t ht
  have d := Int.natCast_dvd_natCast.mpr (dvd_mul_left k 3)
  rw [gcd_eq (ea.of_dvd d),gcd_eq (eb.of_dvd d)] at e
  have da : ¬ (k:ℤ) ∣ a := mt (div_iff (dvd_mul_left k 3) ea).mpr h
  have db : ¬ (k:ℤ) ∣ b := by
    rw [Int.natCast_dvd,← Nat.gcd_eq_right_iff_dvd,← e,Nat.gcd_eq_right_iff_dvd]
    exact mt Int.natCast_dvd.mpr da
  exact (respect up ea (Int.ModEq.refl _)).trans ((adjoined_value l no full _ oa ha da).trans
    ((sign a b oa ob ha hb da db e).trans ((adjoined_value l no full _ ob hb db).symm.trans
      (respect up eb.symm (Int.ModEq.refl _)))))

end FirstPrimes.ClassReduction
