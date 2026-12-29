import MixedTower
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! Concrete classes for the mixed tower theorem. Congruences are sufficient
for an entire infinite family. The notation U P C uses C = -Q. -/

namespace FirstPrimes.TowerSigns
open FirstPrimes.Lucas FirstPrimes.CyclotomicValuation
variable {P C P' C' : ℤ} {M d p q : ℕ}

theorem pair_avoid (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (ex : ¬ p ∣ q-1 ∧ ¬ p ∣ q+1) (ex' : ¬ q ∣ p-1 ∧ ¬ q ∣ p+1) :
    NoReturn (p*q) := by
  intro r hr div
  rcases hr.dvd_mul.mp div with e|e
  · have eq : p=r := (hp.dvd_iff_eq hr.ne_one).mp e
    subst r
    have no : ¬ p ∣ q := fun b => ne ((Nat.dvd_prime hq).mp b |>.resolve_left hp.ne_one)
    have g := Nat.dvd_ordCompl_of_dvd_not_dvd (dvd_mul_left q p) no
    exact ⟨fun t => ex'.1 (g.trans t), fun t => ex'.2 (g.trans t)⟩
  · have eq : q=r := (hq.dvd_iff_eq hr.ne_one).mp e
    subst r
    have no : ¬ q ∣ p := fun b => ne.symm ((Nat.dvd_prime hp).mp b |>.resolve_left hq.ne_one)
    have g := Nat.dvd_ordCompl_of_dvd_not_dvd (dvd_mul_right p q) no
    exact ⟨fun t => ex.1 (g.trans t), fun t => ex.2 (g.trans t)⟩

theorem two_powers (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (ex : ¬ p ∣ q-1 ∧ ¬ p ∣ q+1) (ex' : ¬ q ∣ p-1 ∧ ¬ q ∣ p+1)
    (pos : 0<d) (hit : (M:ℤ) ∣ U P C d) (hm : M%4=1)
    (hpr : p^2 ≡ 1 [MOD 2*d]) (hqr : q^2 ≡ 1 [MOD 2*d])
    (test : jacobiSym (U P C (p*q)) M * jacobiSym (U P C p) M *
      jacobiSym (U P C q) M = -1)
    (a b : ℕ) : ∃ l : ℕ, OddAt P C l (p^(a+1)*q^(b+1)) := by
  have hn : 1 < p*q := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)
  have unit : jacobiSym (U P C (p*q)) M ≠ 0 := by
    intro t; rw [t,zero_mul,zero_mul] at test; omega
  have value : jacobiSym (signedPart P C (p*q)) M = -1 := by
    rw [pair_formula cp nz hp hq ne,jacobiSym.mul_left,jacobiSym.mul_left] at test
    have sq (j : ℕ) (h : j ∣ p*q) : jacobiSym (U P C j) M ^ 2 = 1 := by
      have u := lower_unit unit h
      rcases jacobiSym.trichotomy (U P C j) M with e|e|e
      · exact (u e).elim
      all_goals simp [e]
    rw [show ∀ x y z : ℤ, x*y*z*y*z = x*y^2*z^2 by intros; ring,
      sq _ (dvd_mul_right p q),sq _ (dvd_mul_left q p),mul_one,mul_one] at test
    exact test
  rw [pow_succ,pow_succ q,show p^a*p*(q^b*q)=p^a*q^b*(p*q) by ring]
  apply mixed cp nz hn (pair_avoid hp hq ne ex ex') pos hit unit hm value
    (mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))
  intro r hr div
  rcases hr.dvd_mul.mp div with e|e
  · have t := (hp.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow e)
    subst r; exact ⟨dvd_mul_right p q,hpr⟩
  · have t := (hq.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow e)
    subst r; exact ⟨dvd_mul_left q p,hqr⟩

theorem change_coeff (x : P ≡ P' [ZMOD M]) (y : C ≡ C' [ZMOD M]) (j : ℕ) :
    U P C j ≡ U P' C' j [ZMOD M] := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more j ih kh =>
    rw [U.eq_3,U.eq_3 P']
    exact (x.mul kh).add (y.mul ih)

theorem nonunit (cp : IsCoprime P C) (c : 1<C.natAbs) :
    ∀ j, 0 < j → U P C j ≠ 0 := by
  obtain ⟨q,hq,div⟩ := Nat.exists_prime_and_dvd c.ne'
  intro j hj bad
  exact FirstPrimes.RankFactors.coefficient cp hq hj (by rw [bad]; exact dvd_zero _)
    (Int.natCast_dvd.mpr div)

theorem class84 (cp : IsCoprime P C) (c : 1<C.natAbs)
    (x : P ≡ P' [ZMOD M]) (y : C ≡ C' [ZMOD M])
    (hit : (M:ℤ) ∣ U P' C' 84) (hm : M%4=1)
    (test : jacobiSym (U P' C' 41) M * jacobiSym (U P' C' 13) M *
      jacobiSym (U P' C' 29) M = -1)
    (hp : p.Prime) (hq : q.Prime) (hpr : p ≡ 13 [MOD 168]) (hqr : q ≡ 29 [MOD 168])
    (ex : ¬ p ∣ q-1 ∧ ¬ p ∣ q+1) (ex' : ¬ q ∣ p-1 ∧ ¬ q ∣ p+1)
    (a b : ℕ) : ∃ l : ℕ, OddAt P C l (p^(a+1)*q^(b+1)) := by
  have ne : p ≠ q := by
    intro e
    subst q
    exact (by decide : ¬ (13 ≡ 29 [MOD 168])) (hpr.symm.trans hqr)
  have h : (M:ℤ) ∣ U P C 84 := (dvd_sub_right hit).mp (change_coeff x y 84).dvd
  have root := (hpr.pow 2).trans (show 13^2 ≡ 1 [MOD 168] by decide)
  have root' := (hqr.pow 2).trans (show 29^2 ≡ 1 [MOD 168] by decide)
  apply two_powers cp (nonunit cp c) hp hq ne ex ex' (by decide : 0<84) h hm root root' _ a b
  have pair := (hpr.mul hqr).trans (show 13*29 ≡ 41 [MOD 168] by decide)
  rw [residue cp (by decide : 0<84) h pair, residue cp (by decide : 0<84) h hpr,
    residue cp (by decide : 0<84) h hqr,
    jacobiSym.mod_left' (change_coeff x y 41), jacobiSym.mod_left' (change_coeff x y 13),
    jacobiSym.mod_left' (change_coeff x y 29)]
  exact test


set_option maxHeartbeats 1000000 in
theorem family2857 (cp : IsCoprime P C) (c : 1<C.natAbs)
    (x : P ≡ 4 [ZMOD 2857]) (y : C ≡ -3 [ZMOD 2857])
    (hp : p.Prime) (hq : q.Prime) (hpr : p ≡ 13 [MOD 168]) (hqr : q ≡ 29 [MOD 168])
    (ex : ¬ p ∣ q-1 ∧ ¬ p ∣ q+1) (ex' : ¬ q ∣ p-1 ∧ ¬ q ∣ p+1)
    (a b : ℕ) : ∃ l : ℕ, OddAt P C l (p^(a+1)*q^(b+1)) := by
  apply class84 cp c (M:=2857) (P':=4) (C':=-3) x y _ (by decide) _ hp hq hpr hqr ex ex' a b
  · apply Int.dvd_of_emod_eq_zero
    decide +kernel
  · rw [jacobiSym.mod_left' (show U (4:ℤ) (-3) 41 % (2857:ℕ) = (1904:ℤ) % (2857:ℕ) by decide +kernel),
      jacobiSym.mod_left' (show U (4:ℤ) (-3) 13 % (2857:ℕ) = (58:ℤ) % (2857:ℕ) by decide +kernel),
      jacobiSym.mod_left' (show U (4:ℤ) (-3) 29 % (2857:ℕ) = (1953:ℤ) % (2857:ℕ) by decide +kernel)]
    norm_num

set_option maxHeartbeats 1000000 in
theorem family3529 (cp : IsCoprime P C) (c : 1<C.natAbs)
    (x : P ≡ 2 [ZMOD 3529]) (y : C ≡ -5 [ZMOD 3529])
    (hp : p.Prime) (hq : q.Prime) (hpr : p ≡ 13 [MOD 168]) (hqr : q ≡ 29 [MOD 168])
    (ex : ¬ p ∣ q-1 ∧ ¬ p ∣ q+1) (ex' : ¬ q ∣ p-1 ∧ ¬ q ∣ p+1)
    (a b : ℕ) : ∃ l : ℕ, OddAt P C l (p^(a+1)*q^(b+1)) := by
  apply class84 cp c (M:=3529) (P':=2) (C':=-5) x y _ (by decide) _ hp hq hpr hqr ex ex' a b
  · apply Int.dvd_of_emod_eq_zero
    decide +kernel
  · rw [jacobiSym.mod_left' (show U (2:ℤ) (-5) 41 % (3529:ℕ) = (772:ℤ) % (3529:ℕ) by decide +kernel),
      jacobiSym.mod_left' (show U (2:ℤ) (-5) 13 % (3529:ℕ) = (2785:ℤ) % (3529:ℕ) by decide +kernel),
      jacobiSym.mod_left' (show U (2:ℤ) (-5) 29 % (3529:ℕ) = (203:ℤ) % (3529:ℕ) by decide +kernel)]
    norm_num

set_option maxHeartbeats 1000000 in
theorem family337 (cp : IsCoprime P C) (c : 1<C.natAbs)
    (x : P ≡ 3 [ZMOD 337]) (y : C ≡ -4 [ZMOD 337])
    (hp : p.Prime) (hq : q.Prime) (hpr : p ≡ 13 [MOD 168]) (hqr : q ≡ 29 [MOD 168])
    (ex : ¬ p ∣ q-1 ∧ ¬ p ∣ q+1) (ex' : ¬ q ∣ p-1 ∧ ¬ q ∣ p+1)
    (a b : ℕ) : ∃ l : ℕ, OddAt P C l (p^(a+1)*q^(b+1)) := by
  apply class84 cp c (M:=337) (P':=3) (C':=-4) x y _ (by decide) _ hp hq hpr hqr ex ex' a b
  · apply Int.dvd_of_emod_eq_zero
    decide +kernel
  · rw [jacobiSym.mod_left' (show U (3:ℤ) (-4) 41 % (337:ℕ) = (240:ℤ) % (337:ℕ) by decide +kernel),
      jacobiSym.mod_left' (show U (3:ℤ) (-4) 13 % (337:ℕ) = (181:ℤ) % (337:ℕ) by decide +kernel),
      jacobiSym.mod_left' (show U (3:ℤ) (-4) 29 % (337:ℕ) = (12:ℤ) % (337:ℕ) by decide +kernel)]
    norm_num

theorem real_example (a b : ℕ) :
    ∃ l : ℕ, OddAt 4 (-3) l (13^(a+1)*29^(b+1)) :=
  family2857 (P:=4) (C:=-3) (p:=13) (q:=29) ⟨1,1,by norm_num⟩ (by decide) rfl rfl
    (by decide) (by decide) rfl rfl (by decide) (by decide) a b

theorem complex_example (a b : ℕ) :
    ∃ l : ℕ, OddAt 2 (-5) l (13^(a+1)*29^(b+1)) :=
  family3529 (P:=2) (C:=-5) (p:=13) (q:=29) ⟨3,1,by norm_num⟩ (by decide) rfl rfl
    (by decide) (by decide) rfl rfl (by decide) (by decide) a b

#print axioms two_powers
#print axioms class84
#print axioms family2857
#print axioms family3529
#print axioms family337
#print axioms real_example
#print axioms complex_example

end FirstPrimes.TowerSigns
