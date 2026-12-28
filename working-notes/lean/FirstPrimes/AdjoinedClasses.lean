import FirstPrimes.ClassReduction

namespace FirstPrimes.AdjoinedClasses
open FirstPrimes.ResidueMoves FirstPrimes.FourTerm FirstPrimes.NormalizePair FirstPrimes.AuxiliaryThree
open FirstPrimes.TransferBits FirstPrimes.FloorBoundary FirstPrimes.VanishingBridge
open FirstPrimes.ClassReduction

variable {k : ℕ} {ps : List ℕ}

theorem choose_y (odd : Odd k) (no : ¬ 3 ∣ k) (cover : Covers (3*k) (3::ps))
    (g : ℕ) (dg : g ∣ k) :
    ∃ y : ℤ, y%3 = 2 ∧ y.natAbs.gcd k = g ∧
      (y+1).natAbs.Coprime k ∧ (y-2).natAbs.Coprime k := by
  obtain ⟨m,rfl⟩ := dg
  have co : g.Coprime m := by
    by_contra fail
    obtain ⟨p,hp,pg,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
    have d := dvd_mul_of_dvd_left pg m
    have ne : p ≠ 3 := by rintro rfl;exact no d
    exact (cover p hp (dvd_mul_of_dvd_right d 3) ne).2
      (dvd_mul_of_dvd_right (Nat.mul_dvd_mul pg pm) 3)
  obtain ⟨u,ug,um⟩ := Nat.chineseRemainder co 0 1
  obtain ⟨y,hy,hu⟩ := Nat.chineseRemainder (Nat.prime_three.coprime_iff_not_dvd.mpr no) 2 u
  have a : (y:ℤ) ≡ 0 [ZMOD (g:ℤ)] := by
    simpa using Int.natCast_modEq_iff.mpr ((hu.of_dvd (dvd_mul_right g m)).trans ug)
  have b : (y:ℤ) ≡ 1 [ZMOD (m:ℤ)] := by
    simpa using Int.natCast_modEq_iff.mpr ((hu.of_dvd (dvd_mul_left m g)).trans um)
  have unit : y.Coprime m := by
    simpa [Nat.Coprime] using gcd_eq b
  refine ⟨y,by simpa [Int.ModEq] using Int.natCast_modEq_iff.mpr hy,?_,?_,?_⟩
  · rw [Int.natAbs_natCast,Nat.gcd_comm,unit.symm.gcd_mul_right_cancel, Nat.gcd_comm]
    simpa using gcd_eq a
  · rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
      gcd_eq (a.add (Int.ModEq.refl 1)),gcd_eq (b.add (Int.ModEq.refl 1))]
    norm_num
    exact Odd.of_dvd_nat odd (dvd_mul_left _ _)
  · rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
      gcd_eq (a.sub (Int.ModEq.refl 2)),gcd_eq (b.sub (Int.ModEq.refl 2))]
    norm_num
    exact Odd.of_dvd_nat odd (dvd_mul_right _ _)

theorem unit_second (l : Level k ps) (up : Level (3*k) (3::ps))
    (no : ¬ 3 ∣ k) (cover : Covers (3*k) (3::ps)) (full : Full k ps) (sign : Constant k)
    (a b : ℤ) (ha : a%3 ≠ 0) (hb : b%3 = 0) (co : b.natAbs.Coprime k) :
    addThree k ps a b = addThree k ps a 3 := by
  obtain ⟨d,nd,ed⟩ := lift 3 k no b (Int.dvd_iff_emod_eq_zero.mpr hb)
  have hd : d.natAbs.Coprime k := by
    rw [Nat.coprime_iff_gcd_eq_one,gcd_eq (ed.of_dvd (Int.natCast_dvd_natCast.mpr
      (dvd_mul_left k 3))),Int.natAbs_mul,Int.natAbs_natCast,(Nat.prime_three.coprime_iff_not_dvd.mpr no).gcd_mul_left_cancel]
      at co
    exact co
  have cd : d.natAbs.Coprime (3*k) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr nd)).symm,hd⟩
  obtain ⟨t,he,eq⟩ := base up.pos (moves up cover) a d 3 cd
  have ht := not_three (dvd_mul_right _ _) ha nd he
  have hg := congrArg (fun n => Nat.gcd n k) he
  simp only [Nat.gcd_assoc,Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_left k 3),Int.natAbs_mul,
    hd.gcd_mul_right_cancel] at hg
  exact (respect up (Int.ModEq.refl _) ed).trans (eq.trans (adjoined_class l up no full sign _ _ ht ha hg))

theorem adjoined (l : Level k ps) (up : Level (3*k) (3::ps))
    (no : ¬ 3 ∣ k) (cover : Covers (3*k) (3::ps)) (full : Full k ps) (sign : Constant k)
    (x z : ℤ) : addThree k ps x z = 0 := by
  apply adjoined_zero l up no cover _ x z
  intro t ht
  obtain ⟨y,hy,hg,hu,hv⟩ := choose_y l.odd no cover _ (Nat.gcd_dvd_right t.natAbs k)
  have two : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by obtain ⟨r,hr⟩ := l.odd;omega)
  have same := adjoined_class l up no full sign
  have scale := unit_second l up no cover full sign
  have u : (y+1)%3 = 0 := by omega
  have v : (y-2)%3 = 0 := by omega
  have h : y%3 ≠ 0 := by omega
  have hh : (2*y)%3 ≠ 0 := by omega
  have base : addThree k ps 1 3 = 0 := by rw [add_value l no _ (by decide),IntervalConstant.zero l no]
  have b : addThree k ps 2 3 = 0 := (same 2 1 (by decide) (by decide)
    (by simpa using two.gcd_eq_one)).trans base
  have law : Laws (addThree k ps) := laws up
  have e := two_equations _ y (law.four _ _) (law.four _ _) law.swap law.neg
    ((scale 1 _ (by decide) u hu).trans base) ((scale 2 _ (by decide) u hu).trans b)
    ((scale 2 _ (by decide) v hv).trans b)
  rw [scale _ _ h u hu,scale _ _ hh v hv,scale _ _ h v hv,
    same _ _ hh h (by rw [Int.natAbs_mul,show (2:ℤ).natAbs = 2 by rfl,two.gcd_mul_left_cancel])] at e
  rw [← add_value l no _ ht,same _ _ ht h hg.symm]
  exact (show ∀ a : FirstPrimes.Adjacent.Bit, a=a+a → a=0 by decide) _ e

end FirstPrimes.AdjoinedClasses
