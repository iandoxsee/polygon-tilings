import GridConclusion

/-! Direct projection across arbitrarily many exponent drops.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N d M Q k : ℕ}

theorem projectStrideF (K : Type*) [Field K] [CharP K 2] (ho : Odd N)
    (hs : SameSupport N d) (k a : ℕ) :
    F K N k (N/d*a) = F K d (foldCut d k) a := by
  have hc := Nat.coprime_two_left.mpr ho
  have odd := Nat.coprime_two_left.mp (hc.of_dvd_right hs.1)
  have stride := Nat.coprime_two_left.mp (hc.of_dvd_right (Nat.div_dvd_of_dvd hs.1))
  rw [← weightedFold K odd a k]
  unfold F gridSum
  apply sum_congr rfl
  intro j _
  have he (y : ℕ) : N.Coprime y ↔ d.Coprime y := by
    refine ⟨fun h => h.of_dvd_left hs.1, fun h => Nat.coprime_of_dvd ?_⟩
    intro p hp hd
    exact hp.coprime_iff_not_dvd.mp (h.of_dvd_left (hs.2 p hp hd))
  have hw := scaleW K stride d (a*(j+1))
  rw [Nat.div_mul_cancel hs.1] at hw
  simp only [entry,he,mul_assoc,hw]

theorem projectStrideD (K : Type*) [Field K] (hs : SameSupport N d)
    (lt : d < N) (u : ℕ → ℕ → ℕ) (a : ℕ) :
    D K N u (N/d*a) = 0 := by
  have h : N/d*d = N := Nat.div_mul_cancel hs.1
  have g : 1 < N/d := by
    by_contra! gt
    have := Nat.mul_le_mul_right d gt
    omega
  obtain ⟨p,hp,hv⟩ := Nat.exists_prime_and_dvd (show N/d ≠ 1 by omega)
  have ht := hs.2 p hp (hv.trans (Nat.div_dvd_of_dvd hs.1))
  have sq : p^2 ∣ N := by
    rw [pow_two]
    exact h ▸ (Nat.mul_dvd_mul hv ht)
  obtain ⟨x,eq⟩ := hv
  rw [eq, mul_assoc]
  exact projectD K hp sq u (x*a)

theorem projectDirect (ho : Odd N) (hN : N=M*Q) (cop : M.Coprime Q)
    (hs : SameSupport N d) (lt : d < N) {u : ℕ → ℕ → ℕ}
    (rows : Meets N M (F K N k) 0 ∨ Meets N M (F K N k) (D K N u)) :
    Meets d (strip Q d) (F K d (foldCut d k)) 0 := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hs.1 ho.pos
  have he : N/d*d = N := Nat.div_mul_cancel hs.1
  have hm : M ∣ N/d * strip Q d := by
    have hc := cop.of_dvd_right (Nat.gcd_dvd_right d Q)
    apply hc.dvd_of_dvd_mul_right
    unfold strip
    rw [mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left d Q),he,hN]
    exact dvd_mul_right _ _
  intro a ha hb
  have hp : 0 < N/d := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hs.1) ho.pos
  have hlt : N/d*a + N/d*strip Q d < N := by
    rw [← mul_add]
    exact (Nat.mul_lt_mul_of_pos_left hb hp).trans_eq he
  have hh := Nat.mul_pos hp ha
  simp only [Pi.zero_apply,add_zero]
  apply CharTwo.add_eq_zero.mpr
  rcases rows with z|f
  · have h := z.jump hh hlt hm
    rw [← Nat.mul_add,projectStrideF K ho hs,projectStrideF K ho hs] at h
    simpa only [Pi.zero_apply,add_zero] using h
  · have h := f.jump hh hlt hm
    rw [← Nat.mul_add,projectStrideF K ho hs,projectStrideF K ho hs,
      projectStrideD K hs lt,projectStrideD K hs lt,add_zero,add_zero] at h
    exact h

end FirstPrimes.Spacing
