import Mathlib.FieldTheory.Finite.Basic

/-! Common exponent consequence of the simultaneous order bound.
The local bounds are hypotheses. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.OneExponent

theorem localBound {p b l M : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hl : l.Coprime (p^b)) (hlpos : 0 < l) (hm : M ≠ 0) (hd : p-1 ∣ M)
    (bound : (orderOf (l : ZMod (p^b))).factorization p ≤ M.factorization p) :
    p^b ∣ l^M-1 := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hl)
  rw [Nat.cast_pow, Nat.cast_one] at e
  have h := orderOf_dvd_of_pow_eq_one e
  rw [Nat.totient_prime_pow hp hb] at h
  have ho : orderOf (l : ZMod (p^b)) ≠ 0 := by
    intro hz
    rw [hz,zero_dvd_iff] at h
    exact (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by have := hp.one_lt; omega)) h
  have hM : orderOf (l : ZMod (p^b)) ∣ M := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q k hq hk
    by_cases he : q = p
    · subst q
      exact (hp.pow_dvd_iff_le_factorization hm).mpr
        (((hp.pow_dvd_iff_le_factorization ho).mp hk).trans bound)
    · have co := ((Nat.coprime_primes hq hp).mpr he).pow k (b-1)
      exact (co.dvd_of_dvd_mul_left (hk.trans h)).trans hd
  have z : (l : ZMod (p^b))^M = 1 := by
    obtain ⟨t,ht⟩ := hM
    rw [ht,pow_mul,pow_orderOf_eq_one,one_pow]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ l^M from Nat.one_le_pow _ _ hlpos)).mp
  apply Nat.ModEq.symm
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_one,Nat.cast_pow,z]

theorem simultaneous {N l M : ℕ} (hn : N ≠ 0) (hl : l.Coprime N)
    (hlpos : 0 < l) (hm : M ≠ 0)
    (multiple : ∀ p : ℕ, p.Prime → p ∣ N → p-1 ∣ M)
    (bounds : ∀ p : ℕ, p.Prime → p ∣ N →
      (orderOf (l : ZMod (p ^ N.factorization p))).factorization p ≤ M.factorization p) :
    N ∣ l^M-1 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  by_cases h : p ∣ N
  · have hc := hl.of_dvd_right (Nat.ordProj_dvd N p)
    exact (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hn).mp hk)).trans
      (localBound hp (hp.factorization_pos_of_dvd hn h) hc hlpos hm
        (multiple p hp h) (bounds p hp h))
  · cases k with
    | zero => simp
    | succ i => exact (h ((dvd_pow_self p (by omega : i+1 ≠ 0)).trans hk)).elim

#print axioms simultaneous
end FirstPrimes.OneExponent
