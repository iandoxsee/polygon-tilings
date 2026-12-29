import PairTriple

/-!
# The transfer at three

The inputs are the local order and character criteria from the
squarefree argument. No character tests on the quotient factors
are taken as hypotheses.
-/
namespace FirstPrimes.PairSpan.Triple

open NumberTheorySymbols

/-- Companion sequence for x² - P x + Q. -/
def companion (P Q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => P
  | n+2 => P * companion P Q (n+1) - Q * companion P Q n

theorem companion_odd {P Q : ℤ} (hp : Odd P) (he : Even Q) (n : ℕ) :
    Odd (companion P Q (n+1)) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact (hp.mul ih).sub_even (he.mul_right _)

/-- A choice of the roots in a field over the residue field at p.
The ratio r is used only at primes away from Q. -/
structure Reduction (p : ℕ) (P Q : ℤ) where
  K : Type
  [field : Field K]
  [charP : CharP K p]
  a : K
  b : K
  r : K
  ha : a ≠ 0
  hb : b ≠ 0
  sum : a+b = (P : K)
  prod : a*b = (Q : K)
  ratio : a = r*b

attribute [instance] Reduction.field Reduction.charP

variable {p q h H : ℕ} {P Q : ℤ}

theorem Reduction.companion_eq (s : Reduction p P Q) (n : ℕ) :
    (companion P Q n : s.K) = s.a^n + s.b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [companion]; ring
  | one => simpa [companion] using s.sum.symm
  | more n h₀ h₁ =>
    rw [companion, Int.cast_sub, Int.cast_mul, Int.cast_mul, h₀, h₁,
      ← s.sum, ← s.prod, pow_succ, pow_succ, pow_succ, pow_succ]
    ring

/-- Frobenius preserves the pair of roots, so the ratio has fourth
power one in characteristic three. -/
theorem Reduction.four (s : Reduction 3 P Q) : s.r^4 = 1 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cube (x : ℤ) : (x : s.K)^3 = x := map_intCast (frobenius s.K 3) x
  have hs : s.a^3+s.b^3 = s.a+s.b := by rw [← add_pow_char, s.sum, cube]
  have hm : s.a^3*s.b^3 = s.a*s.b := by rw [← mul_pow, s.prod, cube]
  have hz : (s.a^3-s.a)*(s.a^3-s.b) = 0 := by
    calc
      _ = s.a^3*(s.a^3+s.b^3-(s.a+s.b))-(s.a^3*s.b^3-s.a*s.b) := by ring
      _ = 0 := by rw [hs,hm]; ring
  apply mul_right_cancel₀ (pow_ne_zero 4 s.hb)
  rw [← mul_pow, ← s.ratio, one_mul]
  rcases mul_eq_zero.mp hz with h|h
  · have ha := sub_eq_zero.mp h
    rw [ha] at hs
    have hb := add_left_cancel hs
    have sq {x : s.K} (hn : x ≠ 0) (hc : x^3 = x) : x^2 = 1 :=
      mul_right_cancel₀ hn (by rw [← pow_succ, hc, one_mul])
    rw [show 4 = 2*2 by decide, pow_mul, pow_mul, sq s.ha ha, sq s.hb hb]
  · have ha := sub_eq_zero.mp h
    rw [ha, add_comm s.a s.b] at hs
    have hb := add_left_cancel hs
    rw [show 4 = 3+1 by decide, pow_succ s.a 3, pow_succ s.b 3, ha, hb, mul_comm]

/-- The local input (1) of triple.md. For primes already known to pass
the test, including those dividing QΔ, the premise may be ignored.
Otherwise it suffices to apply the order criterion to one reduction. -/
def LocalCriterion (P Q : ℤ) (q H : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ q →
  (∀ s : Reduction p P Q,
    (orderOf s.r ∣ q-1 ∨ orderOf s.r ∣ q+1) ∧ orderOf s.r ≠ H) →
  J((p : ℤ) | q) = ZMod.χ₄ p

theorem test_three (hq : Odd q) (hq3 : 3 < q) (hH : ¬ H ∣ 4)
    (localTest : LocalCriterion P Q q H) : J(3 | q) = -1 := by
  have e := localTest 3 Nat.prime_three (Nat.odd_iff.mpr (by decide))
    (by omega) (fun s => by
      have d := orderOf_dvd_of_pow_eq_one s.four
      have u := Nat.odd_iff.mp hq
      have h4 : 4 ∣ q-1 ∨ 4 ∣ q+1 := by omega
      exact ⟨h4.imp (fun m => d.trans m) (fun m => d.trans m),
        fun h => hH (h ▸ d)⟩)
  rw [ZMod.χ₄_nat_three_mod_four (by decide : 3%4=3)] at e
  simpa using e

/-- The integer whose prime factors have to be tested. -/
def testProduct (P Q : ℤ) (h : ℕ) : ℤ :=
  let V := companion P Q h
  (V^2 - 3*Q^h)*(V^2 - Q^h)

theorem product_odd (hp : Odd P) (he : Even Q) (hh : 0 < h) :
    Odd (testProduct P Q h) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hv := companion_odd hp he n
  have ev : Even (Q^(n+1)) := by rw [pow_succ]; exact he.mul_left _
  exact (hv.pow.sub_even (ev.mul_left 3)).mul (hv.pow.sub_even ev)

theorem Reduction.divisor (s : Reduction p P Q) (hp : p.Prime)
    (hd : p ∣ (testProduct P Q h).natAbs) :
    orderOf s.r ∣ 6*h ∧ (orderOf s.r ∣ 2*h → p = 3) := by
  have hz := (CharP.intCast_eq_zero_iff s.K p _).mpr (Int.natCast_dvd.mpr hd)
  simp only [testProduct, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at hz
  have e := order_test s.hb s.ratio (congrArg (fun x => x^h) s.prod.symm)
    (s.companion_eq h) hz
  refine ⟨orderOf_dvd_of_pow_eq_one e.1, fun h2 => ?_⟩
  have ht : ((3 : ℕ) : s.K) = 0 := by
    simpa using e.2 (orderOf_dvd_iff_pow_eq_one.mp h2)
  have hd3 := (CharP.cast_eq_zero_iff s.K p 3).mp ht
  exact (Nat.prime_three.eq_one_or_self_of_dvd p hd3).resolve_left hp.ne_one

theorem product_tests (hp : Odd P) (he : Even Q) (hh : 0 < h)
    (hq : q.Prime) (hq3 : 3 < q) (hH : H ∣ 2*h) (h6 : 6*h ∣ q-1 ∨ 6*h ∣ q+1)
    (s : Reduction q P Q) (hs : orderOf s.r = H)
    (localTest : LocalCriterion P Q q H) (ht : J(3 | q) = -1) :
    PrimeTests q (testProduct P Q h) := by
  intro l hl hd
  have hol : Odd l := Nat.odd_iff.mpr (hl.eq_two_or_odd.resolve_left (by
    intro e
    subst l
    exact Nat.not_even_iff_odd.mpr (product_odd hp he hh).natAbs
      (even_iff_two_dvd.mpr hd)))
  have hne : l ≠ q := by
    intro eq
    subst l
    have e := (s.divisor hq hd).2 (hs.symm ▸ hH)
    omega
  by_cases hl3 : l = 3
  · subst l
    rw [ZMod.χ₄_nat_three_mod_four (by decide : 3%4=3)]
    simpa using ht
  apply localTest l hl hol hne
  intro t
  obtain ⟨d6,d2⟩ := t.divisor hl hd
  exact ⟨h6.imp (fun h => d6.trans h) (fun h => d6.trans h), fun e => hl3 (d2 (e.symm ▸ hH))⟩

/-- The two possibilities for the order and the character of Q. -/
def Rows (Q : ℤ) (q h H : ℕ) : Prop :=
  (H = h ∧ J(Q | q) = 1) ∨ (H = 2*h ∧ J(Q | q) = -1)

theorem Reduction.residues (s : Reduction q P Q) (hh : 0 < h)
    (hs : orderOf s.r = H) (hc : Rows Q q h H) :
    (J(Q | q) = 1 ∧ companion P Q h ^ 2 ≡ 4*Q^h [ZMOD (q:ℤ)]) ∨
    (J(Q | q) = -1 ∧ companion P Q h ^ 2 ≡ 0 [ZMOD (q:ℤ)]) := by
  have e := power_test s.ratio (congrArg (fun x => x^h) s.prod.symm) (s.companion_eq h)
  rcases hc with ⟨rfl,hc⟩|⟨rfl,hc⟩
  · refine Or.inl ⟨hc,(CharP.intCast_eq_intCast s.K q).mp ?_⟩
    have hr : s.r^H = 1 := hs ▸ pow_orderOf_eq_one s.r
    simpa using e.1 hr
  · refine Or.inr ⟨hc,(CharP.intCast_eq_intCast s.K q).mp ?_⟩
    have hr : s.r^(2*h) = 1 := hs ▸ pow_orderOf_eq_one s.r
    rw [mul_comm 2 h, pow_mul] at hr
    have hn : s.r^h ≠ 1 := by
      intro m
      have d := orderOf_dvd_of_pow_eq_one m
      rw [hs] at d
      have := Nat.le_of_dvd hh d
      omega
    simpa using e.2 ((sq_eq_one_iff.mp hr).resolve_left hn)

theorem three_dvd_neighbor (hq : q.Prime) (hq3 : 3 < q) (ht : J(3 | q) = -1) :
    (q % 4 = 1 ∧ 3 ∣ q+1) ∨ (q % 4 = 3 ∧ 3 ∣ q-1) := by
  have hn : ¬ 3 ∣ q := by
    intro h
    rcases hq.eq_one_or_self_of_dvd 3 h with a|a <;> omega
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  have ho3 : Odd (3:ℕ) := Nat.odd_iff.mpr (by decide)
  rcases (show q%4 = 1 ∨ q%4 = 3 by omega) with e|e
  · refine Or.inl ⟨e,?_⟩
    by_contra h
    have ha : J((q : ℤ) | 3) = J(1 | 3) := jacobiSym.mod_left' (by omega)
    have r := jacobiSym.quadratic_reciprocity_one_mod_four e ho3
    rw [ha, jacobiSym.one_left] at r
    have : (1:ℤ) = J(3 | q) := by simpa using r
    omega
  · refine Or.inr ⟨e,?_⟩
    by_contra h
    have ha : J((q : ℤ) | 3) = J(-1 | 3) := jacobiSym.mod_left' (by omega)
    have r := jacobiSym.quadratic_reciprocity_three_mod_four e (by decide : 3%4=3)
    rw [ha, jacobiSym.at_neg_one ho3,
      ZMod.χ₄_nat_three_mod_four (by decide : 3%4=3)] at r
    have : (-1:ℤ) = -J(3 | q) := by simpa using r
    omega

theorem no_six (hp : Odd P) (he : Even Q) (hqpos : 0 < Q)
    (hh : 3 ≤ h) (ho : Odd h) (hq : q.Prime) (hq3 : 3 < q) (hq4 : q%4 = 1)
    (s : Reduction q P Q) (hs : orderOf s.r = H) (hc : Rows Q q h H)
    (localTest : LocalCriterion P Q q H) : ¬ 6*h ∣ q+1 := by
  intro h6
  have hH : H ∣ 2*h := by
    rcases hc with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  have h3 : 3 ∣ q+1 := (show 3 ∣ 6*h from dvd_mul_of_dvd_left (by decide) h).trans h6
  have hv : Odd (companion P Q h) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    rw [hn]
    exact companion_odd hp he n
  exact no_triple_power hq4 h3 ho (by omega) hqpos (even_iff_two_dvd.mp he) hv
    (s.residues (by omega) hs hc)
    (product_tests hp he (by omega) hq hq3 hH (Or.inr h6) s hs localTest (at_three hq4 h3))

/-- In the other parity branch the product of the two tests alone
suffices. A minus sign in the integer is absorbed by the character. -/
private theorem mod_four_test {X : ℤ} (hq4 : q%4 = 3) (hx : X%4 = 1)
    (ht : PrimeTests q X) : J(X | q) = 1 := by
  have aux (n : ℕ) (hn : n ≠ 0)
      (hc : ∀ p : ℕ, p.Prime → p ∣ n → J((p:ℤ) | q) = ZMod.χ₄ p) :
      J((n:ℤ) | q) = ZMod.χ₄ n := by
    induction n using Nat.recOnMul with
    | zero => contradiction
    | one => simp [jacobiSym.one_left]
    | prime p hp => exact hc p hp (dvd_refl _)
    | mul a b ha hb =>
      have ea := ha (left_ne_zero_of_mul hn)
        (fun p hp hd => hc p hp (hd.trans (dvd_mul_right a b)))
      have eb := hb (right_ne_zero_of_mul hn)
        (fun p hp hd => hc p hp (hd.trans (dvd_mul_left b a)))
      rw [Nat.cast_mul, jacobiSym.mul_left, Nat.cast_mul, map_mul, ea, eb]
  have e := aux X.natAbs (by omega) ht
  by_cases hp : 0 ≤ X
  · rw [Int.natAbs_of_nonneg hp, ZMod.χ₄_nat_one_mod_four (by omega)] at e
    exact e
  · have ho : Odd q := Nat.odd_iff.mpr (by omega)
    rw [Int.ofNat_natAbs_of_nonpos (by omega), jacobiSym.neg _ ho,
      ZMod.χ₄_nat_three_mod_four hq4, ZMod.χ₄_nat_three_mod_four (by omega)] at e
    omega

theorem no_six_minus (hp : Odd P) (he : Even Q)
    (hh : 3 ≤ h) (ho : Odd h) (hq : q.Prime) (hq3 : 3 < q) (hq4 : q%4 = 3)
    (s : Reduction q P Q) (hs : orderOf s.r = H) (hc : Rows Q q h H)
    (localTest : LocalCriterion P Q q H) (ht : J(3 | q) = -1) : ¬ 6*h ∣ q-1 := by
  intro h6
  have hH : H ∣ 2*h := by rcases hc with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  have hm := product_tests hp he (by omega) hq hq3 hH (Or.inl h6) s hs localTest ht
  have hv : Odd (companion P Q h) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    rw [hn]
    exact companion_odd hp he n
  have h4 : Q^h % 4 = 0 :=
    Int.emod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd (even_iff_two_dvd.mp he) 2).trans
      (pow_dvd_pow Q (show 2 ≤ h by omega)))
  have hv4 : (companion P Q h)^2 % 4 = 1 := by
    obtain ⟨k,hk⟩ := hv
    rw [hk, show (2*k+1)^2 = 1 + 4*(k^2+k) by ring, Int.add_mul_emod_self_left]
    decide
  have hxy : testProduct P Q h % 4 = 1 := by
    unfold testProduct
    dsimp only
    rw [Int.mul_emod, show (companion P Q h ^ 2 - 3*Q^h)%4 = 1 by omega,
      show (companion P Q h ^ 2 - Q^h)%4 = 1 by omega]
    decide
  have e := mod_four_test hq4 hxy hm
  have hcxy : testProduct P Q h ≡ 3*(Q^h)^2 [ZMOD (q:ℤ)] := by
    rcases s.residues (by omega) hs hc with ⟨_,u⟩|⟨_,u⟩
    · have v := (u.sub (Int.ModEq.refl (3*Q^h))).mul (u.sub (Int.ModEq.refl (Q^h)))
      rw [show (4*Q^h - 3*Q^h)*(4*Q^h - Q^h) = 3*(Q^h)^2 by ring] at v
      exact v
    · have v := (u.sub (Int.ModEq.refl (3*Q^h))).mul (u.sub (Int.ModEq.refl (Q^h)))
      rw [show (0 - 3*Q^h)*(0 - Q^h) = 3*(Q^h)^2 by ring] at v
      exact v
  rw [jacobiSym.mod_left' (b := q) hcxy, jacobiSym.mul_left, ht, jacobiSym.pow_left,
    jacobiSym.pow_left] at e
  rcases hc with ⟨_,u⟩|⟨_,u⟩
  · rw [u, one_pow] at e
    contradiction
  · rw [u, ho.neg_one_pow] at e
    contradiction

/-- q - e in the notation of triple.md. -/
def neighbor (q : ℕ) : ℕ := if q%4 = 1 then q+1 else q-1

/-- The squarefree local hypotheses force 3 into h and exclude it
from the complementary factor. -/
theorem three_forced (hp : Odd P) (he : Even Q) (hqpos : 0 < Q)
    (hh : 3 ≤ h) (ho : Odd h) (hq : q.Prime) (hq3 : 3 < q)
    (s : Reduction q P Q) (hs : orderOf s.r = H) (hc : Rows Q q h H)
    (localTest : LocalCriterion P Q q H)
    (hd : 2*h ∣ neighbor q) :
    3 ∣ h ∧ ¬ 3 ∣ neighbor q / (2*h) := by
  have hqodd := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  have hH : ¬ H ∣ 4 := by
    intro d
    have m := Nat.le_of_dvd (by decide : 0 < 4) d
    have hhodd := Nat.odd_iff.mp ho
    have hH3 : H = 3 := by rcases hc with ⟨e,_⟩|⟨e,_⟩ <;> omega
    rw [hH3] at d
    exact (by decide : ¬3 ∣ 4) d
  have ht := test_three hqodd hq3 hH localTest
  have h3 : 3 ∣ neighbor q := by
    unfold neighbor
    rcases three_dvd_neighbor hq hq3 ht with ⟨e,d⟩|⟨e,d⟩ <;> simp [e,d]
  have hn : ¬ 3 ∣ neighbor q / (2*h) := by
    intro d
    by_cases e : q%4 = 1
    · have m := (Nat.dvd_div_iff_mul_dvd hd).mp d
      rw [neighbor, if_pos e, show 2*h*3 = 6*h by omega] at m
      exact no_six hp he hqpos hh ho hq hq3 e s hs hc localTest m
    · have m := (Nat.dvd_div_iff_mul_dvd hd).mp d
      rw [neighbor, if_neg e, show 2*h*3 = 6*h by omega] at m
      have := Nat.odd_iff.mp hqodd
      exact no_six_minus hp he hh ho hq hq3 (by omega) s hs hc localTest ht m
  rw [← Nat.mul_div_cancel' hd] at h3
  have h2 := (Nat.prime_three.dvd_mul.mp h3).resolve_right hn
  exact ⟨(Nat.prime_three.dvd_mul.mp h2).resolve_left (by decide), hn⟩

#print axioms three_forced
end FirstPrimes.PairSpan.Triple
