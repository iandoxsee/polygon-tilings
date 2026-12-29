import TowerSigns

/-! Frobenius fixes the sign of a hypothetical square quotient at any
power of an odd prime away from the discriminant. Thus one contrary
Jacobi symbol suffices, even if the other sign would agree with it. -/

namespace FirstPrimes.TowerSigns
open FirstPrimes.Lucas FirstPrimes.CyclotomicValuation FirstPrimes.CycloOrder

variable {P C : ℤ} {p M n d : ℕ}

theorem jac_sign (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C) :
    jacobiSym (P^2+4*C) p = 1 ∨ jacobiSym (P^2+4*C) p = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  apply legendreSym.eq_one_or_neg_one
  rwa [Ne, CharP.intCast_eq_zero_iff _ p]

/-- Each step in the tower multiplies the term by the Legendre symbol of
the discriminant modulo p. This does not need coprimality of P and C. -/
theorem term_mod (hp : p.Prime) (op : Odd p)
    (hd : ¬ (p:ℤ) ∣ P^2+4*C) (a : ℕ) :
    U P C (p^(a+1)) ≡ jacobiSym (P^2+4*C) p * U P C (p^a) [ZMOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨u,v,hs,ht⟩ := roots F P C
  have discr : ((P^2+4*C:ℤ) : F) = (u-v)^2 := by
    push_cast
    rw [← hs, show (C:F) = -(u*v) by rw [ht,neg_neg]]
    ring
  have diff : u-v ≠ 0 := by
    intro h
    apply hd
    rw [← CharP.intCast_eq_zero_iff F p, discr, h, zero_pow (by decide)]
  have chi : (jacobiSym (P^2+4*C) p : F) = ((u-v)^2)^(p/2) := by
    rw [← discr, ← jacobiSym.legendreSym.to_jacobiSym]
    have w := congrArg (algebraMap (ZMod p) F) (legendreSym.eq_pow p (P^2+4*C))
    rwa [map_intCast,map_pow,map_intCast] at w
  rw [← CharP.intCast_eq_intCast F p, Int.cast_mul, chi]
  apply mul_left_cancel₀ diff
  rw [(binet P C u v hs ht _).1, pow_succ p, pow_mul, pow_mul,
    ← sub_pow_char, ← (binet P C u v hs ht _).1, mul_pow,
    ← frobenius_def p ((U P C (p^a) : ℤ):F), map_intCast, ← pow_mul,
    ← mul_assoc, ← pow_succ', show 2*(p/2)+1=p by have := Nat.odd_iff.mp op; omega]

theorem term_ne (hp : p.Prime) (op : Odd p)
    (hd : ¬ (p:ℤ) ∣ P^2+4*C) (a : ℕ) :
    ¬ (p:ℤ) ∣ U P C (p^a) := by
  induction a with
  | zero => rw [pow_zero,U.eq_2]; exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  | succ a ih =>
    intro bad
    have e := (term_mod hp op hd a).dvd
    have h := (dvd_sub_left bad).mp e
    rcases jac_sign hp hd with w|w
    · rw [w,one_mul] at h; exact ih h
    · rw [w,neg_one_mul,dvd_neg] at h; exact ih h

theorem quotient_mod (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (op : Odd p) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (a : ℕ) :
    signedPart P C (p^(a+1)) ≡ jacobiSym (P^2+4*C) p [ZMOD p] := by
  have e := (term_mod hp op hd a).dvd
  rw [prime_power_quotient cp nz hp a,← sub_mul] at e
  exact Int.modEq_iff_dvd.mpr (((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp e).resolve_right
    (term_ne hp op hd a))

theorem all_factors_mod {m : ℕ} (hm : m ≠ 0)
    (good : ∀ q : ℕ, q.Prime → q ∣ m → n ∣ q-1 ∨ n ∣ q+1) :
    m^2 ≡ 1 [MOD n] := by
  induction m using Nat.recOnMul with
  | zero => exact (hm rfl).elim
  | one => rw [one_pow]
  | prime q hq =>
    have pos := hq.pos
    rcases good q hq (dvd_refl _) with e|e
    · simpa only [one_pow] using ((Nat.modEq_iff_dvd' pos).mpr e).symm.pow 2
    · rw [Nat.modEq_iff_dvd]
      refine ⟨-((q:ℤ)-1)*((q:ℤ)+1)/(n:ℤ), ?_⟩
      have div : (n:ℤ) ∣ -((q:ℤ)-1)*((q:ℤ)+1) :=
        dvd_mul_of_dvd_right (by exact_mod_cast e) _
      rw [Int.mul_ediv_cancel' div]
      push_cast
      ring
  | mul x y ix iy =>
    have a := ix (left_ne_zero_of_mul hm)
      (fun q hq he => good q hq (he.trans (dvd_mul_right _ _)))
    have b := iy (right_ne_zero_of_mul hm)
      (fun q hq he => good q hq (he.trans (dvd_mul_left _ _)))
    simpa only [mul_pow, one_mul] using a.mul b

theorem square_root_mod (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (a y : ℕ)
    (div : y ∣ (signedPart P C (p^(a+1))).natAbs) : y^2 ≡ 1 [MOD p^(a+1)] := by
  have hn := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
  have ne : y ≠ 0 := (Nat.pos_of_dvd_of_pos div (signed_ne cp nz hn)).ne'
  apply all_factors_mod ne
  intro q hq h
  letI : Fact q.Prime := ⟨hq⟩
  have hit := h.trans div
  have nq : ¬q ∣ p^(a+1) := by
    intro w
    have eq : q=p := (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow w) |>.resolve_left hq.ne_one
    exact no_old_prime_power cp nz hp hd a (eq ▸ hit)
  have ord := (order_test (signed_factors cp nz) hn (nz _ (by omega)) cp
    (Int.natCast_dvd.mpr hit)).2
  rwa [Nat.factorization_eq_zero_of_not_dvd nq, pow_zero,Nat.div_one] at ord


theorem force_sign (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (op : Odd p) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (a y : ℕ) {s : ℤ}
    (hs : s=1 ∨ s= -1) (eq : signedPart P C (p^(a+1)) = s*(y:ℤ)^2) :
    s = jacobiSym (P^2+4*C) p := by
  have div : y ∣ (signedPart P C (p^(a+1))).natAbs := by
    rw [eq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have e := (square_root_mod cp nz hp hd a y div).of_dvd
    (dvd_pow_self p (Nat.succ_ne_zero a))
  have t : (y:ℤ)^2 ≡ 1 [ZMOD p] := by
    rw [Int.modEq_iff_dvd]
    simpa using Nat.modEq_iff_dvd.mp e
  have compare := quotient_mod cp nz hp op hd a
  rw [eq] at compare
  have step : s ≡ jacobiSym (P^2+4*C) p [ZMOD p] := by
    simpa using (t.mul_left s).symm.trans compare
  have small : ¬ (p:ℤ) ∣ 2 := by
    have gt := hp.two_le
    have := Nat.odd_iff.mp op
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega)
  rcases hs with rfl|rfl <;> rcases jac_sign hp hd with h|h <;>
    rw [h] at step ⊢
  · exact (small (by simpa using step.symm.dvd)).elim
  · exact (small (by simpa using step.dvd)).elim

theorem failure_quotient (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (op : Odd p) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (a : ℕ)
    (fail : ¬ ∃ q : ℕ, OddAt P C q (p^(a+1))) :
    ∃ y : ℕ, signedPart P C (p^(a+1)) = jacobiSym (P^2+4*C) p * (y:ℤ)^2 := by
  rw [tower_iff cp nz hp hd a,not_not] at fail
  obtain ⟨y,eq⟩ := fail
  rw [prime_power_quotient cp nz hp a,Int.natAbs_mul] at eq
  have e : (signedPart P C (p^(a+1))).natAbs = ((y:ℤ)^2).natAbs := by
    rw [Int.natAbs_pow,Int.natAbs_natCast]
    exact mul_right_cancel₀ (Int.natAbs_ne_zero.mpr (nz _ (pow_pos hp.pos a))) eq
  refine ⟨y, ?_⟩
  rcases Int.natAbs_eq_natAbs_iff.mp e with w|w
  · have pos := force_sign cp nz hp op hd a y (Or.inl rfl) (by rw [one_mul]; exact w)
    rw [← pos, one_mul, w]
  · have neg := force_sign cp nz hp op hd a y (Or.inr rfl) (by rw [neg_one_mul]; exact w)
    rw [← neg, neg_one_mul, w]

theorem inert_positive (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (op : Odd p) (hd : ¬ (p:ℤ) ∣ P^2+4*C)
    (inert : jacobiSym (P^2+4*C) p = -1) (a : ℕ)
    (pos : 0 < U P C (p^(a+1)) * U P C (p^a)) :
    ∃ q : ℕ, OddAt P C q (p^(a+1)) := by
  by_contra fail
  obtain ⟨y,eq⟩ := failure_quotient cp nz hp op hd a fail
  rw [prime_power_quotient cp nz hp a, eq, inert] at pos
  nlinarith [sq_nonneg ((y:ℤ)*U P C (p^a))]


/-- The positive trace real-root recurrence stays strictly positive. -/
theorem real_growth (hp : 0<P) (disc : 0 < P^2+4*C) (j : ℕ) :
    0 < U P C (j+1) ∧ P * U P C j < 2 * U P C (j+1) ∧ 0 ≤ U P C j := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    have s := mul_lt_mul_of_pos_left ih.2.1 hp
    have t := mul_nonneg disc.le ih.2.2
    have u := mul_pos hp ih.1
    rw [U.eq_3]
    exact ⟨by nlinarith only [s,t,u], by nlinarith only [s,t,u], ih.1.le⟩

theorem twist (P C : ℤ) (j : ℕ) :
    U (-P) C j = -((-1:ℤ)^j) * U P C j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more i ih jh =>
    rw [U.eq_3, U.eq_3 P, ih,jh,pow_succ,pow_succ]
    ring

theorem real_signs (hP : P ≠ 0) (disc : 0 < P^2+4*C) :
    (∀ j : ℕ, 0<j → U P C j ≠ 0) ∧ (∀ j : ℕ, Odd j → 0<U P C j) := by
  have w (a : ℤ) (ha : 0<a) (da : 0 < a^2+4*C) (j : ℕ) (hj : 0<j) :
      0 < U a C j := by
    cases j with
    | zero => omega
    | succ i => exact (real_growth ha da i).1
  rcases lt_or_gt_of_ne hP with h|h
  · have z := w (-P) (by omega) (by simpa using disc)
    constructor
    · intro j hj bad
      have e := z j hj
      rw [twist,bad,mul_zero] at e
      exact lt_irrefl _ e
    · intro j oj
      have e := z j oj.pos
      rwa [twist,oj.neg_one_pow, neg_neg,one_mul] at e
  · exact ⟨fun j hj => (w P h disc j hj).ne',fun j oj => w P h disc j oj.pos⟩

theorem inert_real (cp : IsCoprime P C) (hP : P ≠ 0) (disc : 0 < P^2+4*C)
    (hp : p.Prime) (op : Odd p) (inert : jacobiSym (P^2+4*C) p = -1) (a : ℕ) :
    ∃ q : ℕ, OddAt P C q (p^(a+1)) := by
  have hd : ¬ (p:ℤ) ∣ P^2+4*C := by
    letI : Fact p.Prime := ⟨hp⟩
    intro e
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym,
      (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr e, MulChar.map_zero] at inert
    exact (by decide : (0:ℤ) ≠ -1) inert
  obtain ⟨nz,w⟩ := real_signs hP disc
  exact inert_positive cp nz hp op hd inert a
    (mul_pos (w (p^(a+1)) op.pow) (w (p^a) op.pow))

/-- One test, with no restriction on the sign of the discriminant. -/
theorem contrary (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (op : Odd p) (hd : ¬ (p:ℤ) ∣ P^2+4*C)
    (pos : 0<d) (hit : (M:ℤ) ∣ U P C d) (root : p^2 ≡ 1 [MOD 2*d])
    (test : jacobiSym (U P C p) M ≠ jacobiSym (jacobiSym (P^2+4*C) p) M) (a : ℕ) :
    ∃ q : ℕ, OddAt P C q (p^(a+1)) := by
  by_contra fail
  obtain ⟨y,eq⟩ := failure_quotient cp nz hp op hd a fail
  have h := adjacent cp pos hit root a
  rw [prime_power_quotient cp nz hp a, eq, jacobiSym.mul_left, jacobiSym.mul_left,
    jacobiSym.pow_left, show ∀ x z w : ℤ, x*z^2*w*w = x*(z*w)^2 by intros; ring,
    ← jacobiSym.mul_left] at h
  apply test
  rw [← h]
  rcases jacobiSym.trichotomy ((y:ℤ)*U P C (p^a)) M with e|e|e
  · rw [e,zero_pow (by decide : 2≠0), mul_zero] at h
    have good := residue cp pos hit root
    obtain ⟨z,hz⟩ := U_dvd_of_index_dvd P C (dvd_pow_self p (by decide : 2 ≠ 0))
    rw [hz,jacobiSym.mul_left,← h,zero_mul,U.eq_2,jacobiSym.one_left] at good
    exact (zero_ne_one good).elim
  all_goals simp [e]

theorem plus_inert (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (op : Odd p) (hd : ¬ (p:ℤ) ∣ P^2+4*C)
    (inert : jacobiSym (P^2+4*C) p = -1)
    (od : Odd d) (hit : (M:ℤ) ∣ U P C d) (r : d ∣ p-1) (hm : M%4=3) (a : ℕ) :
    ∃ q : ℕ, OddAt P C q (p^(a+1)) := by
  have op' := Nat.odd_iff.mp op
  have t := (Nat.coprime_two_left.mpr od).mul_dvd_of_dvd_of_dvd (by omega) r
  apply contrary cp nz hp op hd od.pos hit (plus_root hp.pos t) _ a
  rw [inert,neg_three hm,plus_value cp od.pos hit hp.pos t]
  decide

theorem minus_split (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (op : Odd p) (hd : ¬ (p:ℤ) ∣ P^2+4*C)
    (split : jacobiSym (P^2+4*C) p = 1)
    (od : Odd d) (hit : (M:ℤ) ∣ U P C d) (r : d ∣ p+1) (hm : M%4=3) (a : ℕ) :
    ∃ q : ℕ, OddAt P C q (p^(a+1)) := by
  have op' := Nat.odd_iff.mp op
  have t := (Nat.coprime_two_left.mpr od).mul_dvd_of_dvd_of_dvd (by omega) r
  apply contrary cp nz hp op hd od.pos hit (minus_root hp.pos t) _ a
  rw [split,jacobiSym.one_left,minus_value cp od hit hm t]
  decide

#print axioms term_mod
#print axioms quotient_mod
#print axioms square_root_mod
#print axioms force_sign
#print axioms failure_quotient
#print axioms inert_real
#print axioms contrary
#print axioms plus_inert
#print axioms minus_split

end FirstPrimes.TowerSigns
