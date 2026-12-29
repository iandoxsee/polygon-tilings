import CyclotomicValue

/-! Local residue test for neighboring indices, over any splitting field. -/

namespace FirstPrimes.CyclotomicChain
open Polynomial FirstPrimes.Lucas
variable {P Q : ℤ} {H q j k l : ℕ} {F : Type} [Field F] {x y g b : F}

theorem U_cast (hp : (P:F) = x+y) (hq : (Q:F) = x*y) (i : ℕ) :
    ((U P (-Q) i : ℤ) : F) * (x-y) = x^i - y^i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more i hi hi' =>
    rw [U.eq_3, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_neg,
      add_mul, mul_assoc, mul_assoc _ _ (x-y), hi, hi', hp, hq,
      pow_succ x i, pow_succ y i, pow_succ x (i+1), pow_succ y (i+1), pow_succ x i, pow_succ y i]
    ring

private theorem V_zero (hb : b ≠ 0) (hp : (P:F) = g*b+b) (hq : (Q:F) = g*b*b)
    (hv : ((V P (-Q) j : ℤ) : F) = 0) : g^j = -1 := by
  rw [V_cast hp hq, mul_pow, ← add_one_mul] at hv
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hb))

private theorem U_zero (hb : b ≠ 0) (hp : (P:F) = g*b+b) (hq : (Q:F) = g*b*b)
    (hu : ((U P (-Q) k : ℤ) : F) = 0) : g^k = 1 := by
  have h := U_cast hp hq k
  rw [hu, zero_mul, mul_pow, ← sub_one_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ hb))

private theorem power_test [NeZero (H:F)] (hH : 2 < H)
    (hj : H ∣ j) (hadj : k = j+1 ∨ j = k+1)
    (hpair : (q-1=2*j ∧ q+1=2*k) ∨ (q+1=2*j ∧ q-1=2*k))
    (h2 : (2:F) ≠ 0) (hit : g = -1 ∨ g^j = -1 ∨ g^k = -1 ∨ g^k = 1) :
    eval g (cyclotomic H F) ≠ 0 ∧ (g^(q-1) = 1 ∨ g^(q+1) = 1) := by
  have neg (i : ℕ) (h : g^i = -1) : g^(2*i) = 1 := by
    rw [mul_comm, pow_mul, h, neg_sq, one_pow]
  have either : g^2 = 1 ∨ g^j = -1 ∨ g^(2*k) = 1 := by
    rcases hit with h|h|h|h
    · left; rw [h, neg_sq, one_pow]
    · exact .inr (.inl h)
    · exact .inr (.inr (neg _ h))
    · right; right; rw [mul_comm, pow_mul, h, one_pow]
  constructor
  · intro he
    have hr : IsPrimitiveRoot g H := isRoot_cyclotomic_iff.mp he
    have hn : ¬ H ∣ 2 := fun h => (Nat.not_le_of_gt hH) (Nat.le_of_dvd (by decide) h)
    rcases either with h|h|h
    · exact hn (hr.dvd_of_pow_eq_one _ h)
    · obtain ⟨a,rfl⟩ := hj
      rw [pow_mul, hr.pow_eq_one, one_pow] at h
      exact h2 (by rw [show (2:F) = 1+1 by ring]; exact eq_neg_iff_add_eq_zero.mp h)
    · have hk2 := hr.dvd_of_pow_eq_one _ h
      have hj2 : H ∣ 2*j := dvd_mul_of_dvd_right hj _
      apply hn
      rcases hadj with h'|h'
      · simpa [show 2*k-2*j=2 by omega] using Nat.dvd_sub hk2 hj2
      · simpa [show 2*j-2*k=2 by omega] using Nat.dvd_sub hj2 hk2
  · have ht : g^(2*j) = 1 ∨ g^(2*k) = 1 := by
      rcases either with h|h|h
      · left; rw [pow_mul, h, one_pow]
      · exact .inl (neg _ h)
      · exact .inr h
    rcases hpair with ⟨h,h'⟩|⟨h,h'⟩
    · rwa [h,h']
    · rw [h,h']; exact ht.symm


/-- l need not differ from q. A nonzero square in the prime field is obtained
even though g,b may belong only to a splitting extension. -/
theorem neighbor_residue [Fact l.Prime] [CharP F l]
    (hl : l ≠ 2) (hlH : ¬ l ∣ H) (hH : 2 < H) (hq : q.Prime) (ho : q ≠ 2)
    (hd : ¬ q ∣ H) (hj : H ∣ j)
    (hpair : (q-1=2*j ∧ q+1=2*k) ∨ (q+1=2*j ∧ q-1=2*k))
    (hg : g ≠ 0) (hb : b ≠ 0) (hP : (P:F) = g*b+b) (hQ : (Q:F) = g*b*b)
    (hit : (l:ℤ) ∣ P ∨ (l:ℤ) ∣ V P (-Q) j ∨ (l:ℤ) ∣ V P (-Q) k ∨
      (l:ℤ) ∣ U P (-Q) k) :
    (value (H*q) P Q : ZMod l) ≠ 0 ∧ IsSquare (value (H*q) P Q : ZMod l) := by
  let f := ZMod.castHom (dvd_refl l) F
  have zero (t : ℤ) (ht : (l:ℤ) ∣ t) : (t:F) = 0 := by
    rw [← map_intCast f, (ZMod.intCast_zmod_eq_zero_iff_dvd t l).mpr ht, map_zero]
  have hq2 := hq.two_le
  have h2 : (2:F) ≠ 0 := by
    intro he
    have h : l ∣ 2 := (CharP.cast_eq_zero_iff F l 2).mp (by simpa using he)
    exact hl (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left (Fact.out (p:=l.Prime)).ne_one)
  letI : NeZero (H:F) := ⟨fun h => hlH ((CharP.cast_eq_zero_iff F l H).mp h)⟩
  have hh : g = -1 ∨ g^j = -1 ∨ g^k = -1 ∨ g^k = 1 := by
    rcases hit with h|h|h|h
    · have hz := zero _ h
      rw [hP, ← add_one_mul] at hz
      exact .inl (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_right hb))
    · exact .inr (.inl (V_zero hb hP hQ (zero _ h)))
    · exact .inr (.inr (.inl (V_zero hb hP hQ (zero _ h))))
    · exact .inr (.inr (.inr (U_zero hb hP hQ (zero _ h))))
  obtain ⟨hn,hpow⟩ := power_test hH hj (by omega) hpair h2 hh
  have he : (value (H*q) P Q : ZMod l) = (Q:ZMod l)^((H*q).totient / 2) := by
    apply f.injective
    rw [map_pow, map_intCast, map_intCast, value_quotient hH hq hd hg hP hQ hn hpow]
  have hQ0 : (Q : ZMod l) ≠ 0 := by
    intro h
    have hu : (Q:F) = 0 := by rw [← map_intCast f, h, map_zero]
    exact mul_ne_zero (mul_ne_zero hg hb) hb (hQ.symm.trans hu)
  rw [he]
  refine ⟨pow_ne_zero _ hQ0, Even.isSquare_pow ?_ _⟩
  obtain ⟨a,ha⟩ := Nat.totient_even hH
  rw [Nat.totient_mul (hq.coprime_iff_not_dvd.mpr hd).symm, Nat.totient_prime hq,
    ha, ← two_mul, mul_assoc, Nat.mul_div_cancel_left _ (show 0 < 2 by decide)]
  apply Even.mul_left
  obtain ⟨b',hb'⟩ := hq.odd_of_ne_two ho
  exact ⟨b', by omega⟩

end FirstPrimes.CyclotomicChain
