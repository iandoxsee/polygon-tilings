import NewPowers
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Local tests for every power of a prime in a Lucas sequence.
The recurrence uses the additive coefficient C = -Q. All symbols below have
an explicitly specified positive denominator, or one supplied by a residue
condition. No restrictions on the sign of the discriminant are required.

We allow a divisor M of |U_d|, and a general solution p² = 1 modulo 2d.
The conditions p = ±1 modulo d for odd d are a special case. -/

namespace FirstPrimes.TowerSigns
open FirstPrimes.Lucas FirstPrimes.CyclotomicValuation

variable {P C : ℤ} {M d p j : ℕ}

private theorem congr {x y : ℤ} (e : (M:ℤ) ∣ y-x) :
    jacobiSym x M = jacobiSym y M :=
  jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr e)

theorem coeff_coprime (cp : IsCoprime P C) (hd : 0 < d)
    (hit : (M:ℤ) ∣ U P C d) : (-C).gcd (M:ℤ) = 1 := by
  simp only [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast]
  by_contra bad
  obtain ⟨q,hq,div⟩ := Nat.exists_prime_and_dvd bad
  have qC := div.trans (Nat.gcd_dvd_left _ _)
  have qM := div.trans (Nat.gcd_dvd_right _ _)
  exact FirstPrimes.RankFactors.coefficient cp hq hd
    ((Int.natCast_dvd_natCast.mpr qM).trans hit) (Int.natCast_dvd.mpr qC)

theorem at_cassini (hit : (M:ℤ) ∣ U P C d) :
    jacobiSym (U P C (d+1)) M ^ 2 = jacobiSym (-C) M ^ d := by
  rw [← jacobiSym.pow_left, ← jacobiSym.pow_left]
  apply congr
  rw [← cassini P C d]
  refine ⟨-(P * (U P C d / M) * U P C (d+1)) - C * (U P C d / M) * U P C d, ?_⟩
  have h := Int.mul_ediv_cancel' hit
  linear_combination (P*U P C (d+1) + C*U P C d) * h

theorem next_sq (cp : IsCoprime P C) (hd : 0 < d) (hit : (M:ℤ) ∣ U P C d) :
    jacobiSym (U P C (d+1)) M ^ 2 = 1 := by
  have ne := pow_ne_zero d (jacobiSym.ne_zero (coeff_coprime cp hd hit))
  rw [← at_cassini hit] at ne
  rcases jacobiSym.trichotomy (U P C (d+1)) M with h|h|h
  · simp [h] at ne
  · simp [h]
  · simp [h]

theorem shift (hit : (M:ℤ) ∣ U P C d) (j : ℕ) :
    jacobiSym (U P C (d+j)) M =
    jacobiSym (U P C (d+1)) M * jacobiSym (U P C j) M := by
  rw [← jacobiSym.mul_left]
  apply congr
  cases j with
  | zero => simpa [U.eq_1] using hit
  | succ j =>
    rw [← Nat.add_assoc, U_shift, show ∀ x y : ℤ, x-(x+y) = -y by intros; ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hit C) _)

theorem period (cp : IsCoprime P C) (hd : 0 < d) (hit : (M:ℤ) ∣ U P C d) (j : ℕ) :
    jacobiSym (U P C (2*d+j)) M = jacobiSym (U P C j) M := by
  rw [two_mul, Nat.add_assoc, shift hit (d+j), shift hit j, ← mul_assoc, ← sq, next_sq cp hd hit, one_mul]

theorem residue_le (cp : IsCoprime P C) (hd : 0 < d) (hit : (M:ℤ) ∣ U P C d)
    {i j : ℕ} (le : i ≤ j) (e : i ≡ j [MOD 2*d]) :
    jacobiSym (U P C i) M = jacobiSym (U P C j) M := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp e
  rw [show j = 2*d*k+i by omega]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (2*d*k), Nat.add_assoc, period cp hd hit]
    exact ih

theorem residue (cp : IsCoprime P C) (hd : 0 < d) (hit : (M:ℤ) ∣ U P C d)
    {i j : ℕ} (e : i ≡ j [MOD 2*d]) :
    jacobiSym (U P C i) M = jacobiSym (U P C j) M := by
  rcases le_total i j with h|h
  · exact residue_le cp hd hit h e
  · exact (residue_le cp hd hit h e.symm).symm


/-- One congruence on p² makes the product of the adjacent symbols constant
over all exponents. This version works even for a mixed root of unity mod 2d. -/
theorem adjacent (cp : IsCoprime P C) (hd : 0 < d) (hit : (M:ℤ) ∣ U P C d)
    (root : p^2 ≡ 1 [MOD 2*d]) (a : ℕ) :
    jacobiSym (U P C (p^(a+1))) M * jacobiSym (U P C (p^a)) M =
      jacobiSym (U P C p) M := by
  induction a with
  | zero => simp [U.eq_2, jacobiSym.one_left]
  | succ a ih =>
    have e : p^(a+2) ≡ p^a [MOD 2*d] := by
      rw [pow_add]
      simpa only [mul_one] using root.mul_left (p^a)
    rw [residue cp hd hit e, mul_comm]
    exact ih

/-- Independent of the discriminant sign. A failed witness would force the
same global sign to be accepted by *every* local test. -/
theorem failure_sign (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (a : ℕ)
    (fail : ¬ ∃ q : ℕ, OddAt P C q (p^(a+1))) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ d M : ℕ, 0 < d → (M:ℤ) ∣ U P C d →
      p^2 ≡ 1 [MOD 2*d] → jacobiSym (U P C p) M = jacobiSym s M := by
  rw [tower_iff cp nz hp hd a, not_not] at fail
  obtain ⟨y,h⟩ := fail
  have k : (U P C (p^(a+1))).natAbs = ((y:ℤ)^2 * U P C (p^a)).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h
  have w : ∃ s : ℤ, (s=1 ∨ s= -1) ∧
      U P C (p^(a+1)) = s * ((y:ℤ)^2 * U P C (p^a)) := by
    rcases Int.natAbs_eq_natAbs_iff.mp k with e|e
    · exact ⟨1, Or.inl rfl, by simpa using e⟩
    · exact ⟨-1, Or.inr rfl, by simpa using e⟩
  obtain ⟨s,hs,eq⟩ := w
  refine ⟨s,hs,?_⟩
  intro d M pos hit root
  have j : jacobiSym (U P C p) M ≠ 0 := by
    have good := residue cp pos hit root
    obtain ⟨z,hz⟩ := U_dvd_of_index_dvd P C (dvd_pow_self p (by decide : 2 ≠ 0))
    intro e
    rw [hz,jacobiSym.mul_left,e,zero_mul,U.eq_2,jacobiSym.one_left] at good
    absurd good
    decide
  have e := adjacent cp pos hit root a
  rw [eq, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left] at e
  have w : (jacobiSym (y:ℤ) M * jacobiSym (U P C (p^a)) M)^2 ≠ 0 := by
    intro bad
    apply j
    rw [← e, show ∀ t v w : ℤ, t*(v^2*w)*w=t*(v*w)^2 by intros; ring, bad, mul_zero]
  rw [← jacobiSym.mul_left] at w
  rcases jacobiSym.trichotomy ((y:ℤ) * U P C (p^a)) M with t|t|t
  · simp [t] at w
  all_goals
    rw [← e, show ∀ t v w : ℤ, t*(v^2*w)*w=t*(v*w)^2 by intros; ring, ← jacobiSym.mul_left,
      t]
    simp

theorem neg_three (hm : M%4=3) : jacobiSym (-1) M = -1 := by
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_three_mod_four hm]

theorem neg_one (hm : M%4=1) : jacobiSym (-1) M = 1 := by
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four hm]

theorem single (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C)
    (pos : 0<d) (hit : (M:ℤ) ∣ U P C d) (root : p^2 ≡ 1 [MOD 2*d])
    (hm : M%4=1) (test : jacobiSym (U P C p) M = -1) (a : ℕ) :
    ∃ q : ℕ, OddAt P C q (p^(a+1)) := by
  by_contra fail
  obtain ⟨s,hs,accept⟩ := failure_sign cp nz hp hd a fail
  have e := accept d M pos hit root
  rcases hs with rfl|rfl
  · rw [jacobiSym.one_left] at e; omega
  · rw [neg_one hm] at e; omega

theorem pair {e N : ℕ} (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C)
    (pos : 0<d) (hit : (M:ℤ) ∣ U P C d) (root : p^2 ≡ 1 [MOD 2*d])
    (pos' : 0<e) (hit' : (N:ℤ) ∣ U P C e) (root' : p^2 ≡ 1 [MOD 2*e])
    (hm : M%4=3) (hn : N%4=3)
    (tests : jacobiSym (U P C p) M ≠ jacobiSym (U P C p) N) (a : ℕ) :
    ∃ q : ℕ, OddAt P C q (p^(a+1)) := by
  by_contra fail
  obtain ⟨s,hs,accept⟩ := failure_sign cp nz hp hd a fail
  apply tests
  rw [accept d M pos hit root, accept e N pos' hit' root']
  rcases hs with rfl|rfl
  · rw [jacobiSym.one_left, jacobiSym.one_left]
  · rw [neg_three hm, neg_three hn]

theorem plus_root (pos : 0<p) (r : 2*d ∣ p-1) : p^2 ≡ 1 [MOD 2*d] := by
  have e := ((Nat.modEq_iff_dvd' (by omega : 1≤p)).mpr r).symm.pow 2
  simpa only [one_pow] using e

theorem minus_root (pos : 0<p) (r : 2*d ∣ p+1) : p^2 ≡ 1 [MOD 2*d] := by
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (by exact one_le_pow₀ pos)]
  have e : p^2-1 = (p+1)*(p-1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1≤p by omega)
    rw [hk, Nat.add_sub_cancel_left]
    have : (1+k)^2 = (1+k+1)*k+1 := by ring
    rw [this]; omega
  rw [e]
  exact dvd_mul_of_dvd_left r _

theorem plus_value (cp : IsCoprime P C) (hd : 0 < d) (hit : (M:ℤ) ∣ U P C d)
    (pos : 0<p) (r : 2*d ∣ p-1) : jacobiSym (U P C p) M = 1 := by
  rw [residue cp hd hit ((Nat.modEq_iff_dvd' (by omega : 1≤p)).mpr r).symm,
    U.eq_2, jacobiSym.one_left]

theorem coefficient_value (cp : IsCoprime P C) (od : Odd d) (hit : (M:ℤ) ∣ U P C d)
    (hm : M%4=3) : jacobiSym C M = -1 := by
  have hd := od.pos
  have e := at_cassini hit
  rw [next_sq cp hd hit] at e
  have q : jacobiSym (-C) M = 1 := by
    rcases jacobiSym.eq_one_or_neg_one (coeff_coprime cp hd hit) with a|a
    · exact a
    · rw [a, od.neg_one_pow] at e
      omega
  rw [← neg_one_mul C, jacobiSym.mul_left, neg_three hm] at q
  omega

theorem minus_value (cp : IsCoprime P C) (od : Odd d) (hit : (M:ℤ) ∣ U P C d)
    (hm : M%4=3) (r : 2*d ∣ p+1) : jacobiSym (U P C p) M = -1 := by
  have q := coefficient_value cp od hit hm
  have z := plus_value cp od.pos hit (by omega : 0<p+2) (by simpa using r : 2*d ∣ p+2-1)
  have step : jacobiSym (U P C (p+2)) M = jacobiSym (C * U P C p) M := by
    apply congr
    rw [U.eq_3, show ∀ x y : ℤ, y - (x+y) = -x by intros; ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right
      (hit.trans (U_dvd_of_index_dvd P C ((dvd_mul_left d 2).trans r))) P)
  rw [step,jacobiSym.mul_left,q] at z
  omega

/-- Compare a positive and a negative residue. An odd d may be composite.
For the negative residue we use oddness to see that -C has symbol +1. -/
theorem opposite {e N : ℕ} (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (op : Odd p)
    (od : Odd d) (hit : (M:ℤ) ∣ U P C d) (r : d ∣ p-1) (hm : M%4=3)
    (oe : Odd e) (hit' : (N:ℤ) ∣ U P C e) (r' : e ∣ p+1) (hn : N%4=3) (a : ℕ) :
    ∃ q : ℕ, OddAt P C q (p^(a+1)) := by
  have op' := Nat.odd_iff.mp op
  have t := (Nat.coprime_two_left.mpr od).mul_dvd_of_dvd_of_dvd (by omega) r
  have t' := (Nat.coprime_two_left.mpr oe).mul_dvd_of_dvd_of_dvd (by omega) r'
  apply pair cp nz hp hd od.pos hit (plus_root hp.pos t) oe.pos hit'
    (minus_root hp.pos t') hm hn _ a
  rw [plus_value cp od.pos hit hp.pos t,minus_value cp oe hit' hn t']
  decide

theorem opposite_terms {e : ℕ} (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (op : Odd p)
    (od : Odd d) (r : d ∣ p-1) (hm : (U P C d).natAbs%4=3)
    (oe : Odd e) (r' : e ∣ p+1) (hn : (U P C e).natAbs%4=3) (a : ℕ) :
    ∃ q : ℕ, OddAt P C q (p^(a+1)) :=
  opposite cp nz hp hd op od (Int.natAbs_dvd.mpr (dvd_refl _)) r hm oe
    (Int.natAbs_dvd.mpr (dvd_refl _)) r' hn a

#print axioms adjacent
#print axioms failure_sign
#print axioms single
#print axioms pair
#print axioms coefficient_value
#print axioms opposite
#print axioms opposite_terms

end FirstPrimes.TowerSigns
