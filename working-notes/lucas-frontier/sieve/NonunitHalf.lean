import DyadicHalf

/-! Even dyadic valuations. Strip powers of four before taking a digit. -/
namespace FirstPrimes.DyadicHalf
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
  {σ : R →+* R} {ρ : R →+* k} {u v du dv db : R}

theorem digit_product (h2 : (2:R) ≠ 0) (hρ : (2:k) = 0)
    (hu : ρ u ≠ 0) (hv : ρ v ≠ 0)
    (hd : Digit σ u du) (he : Digit σ v dv) (hb : Digit σ (u*v) db) :
    ρ db = ρ du + ρ dv := by
  unfold Digit at hd he hb
  rw [map_mul, sub_eq_iff_eq_add.mp hd, sub_eq_iff_eq_add.mp he] at hb
  have hu' : u ≠ 0 := fun h => hu (h ▸ map_zero ρ)
  have hv' : v ≠ 0 := fun h => hv (h ▸ map_zero ρ)
  have h : db = du + dv + 2*du*dv := by
    apply mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero 2 (mul_ne_zero hu' hv')))
    linear_combination -hb
  rw [h, map_add, map_add, map_mul, map_mul, map_ofNat, hρ, zero_mul, zero_mul, add_zero]

theorem digit_one_sub_four (h2 : (2:R) ≠ 0) (hρ : (2:k) = 0)
    (z : R) (hd : Digit σ (1-4*z) du) : ρ du = 0 := by
  unfold Digit at hd
  rw [map_sub, map_mul, map_one, map_ofNat] at hd
  have h : (1-4*z)^2 * du = 2*(2*z-4*z^2-σ z) := by
    apply mul_left_cancel₀ h2
    linear_combination -hd
  have h4 : (4:k) = 0 := by rw [show (4:k) = 2*2 by ring, hρ, zero_mul]
  simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat, hρ, h4,
    zero_mul, sub_zero, one_pow, one_mul] using congrArg ρ h

/-- Both l and 1−l are written as powers of 4 times units.
Their product therefore has stripped unit part u*v. -/
theorem digit_even_half {l : R} {n m : ℕ} (h2 : (2:R) ≠ 0) (hρ : (2:k) = 0)
    (hl : l = 4^n * u) (hr : 1-l = 4^m * v)
    (hu : ρ u ≠ 0) (hv : ρ v ≠ 0)
    (hd : Digit σ u du) (he : Digit σ v dv) (hb : Digit σ (u*v) db) :
    ρ du = ρ (l-l^2) + (1-ρ l)^2 * ρ db := by
  have hp := digit_product h2 hρ hu hv hd he hb
  have h4 : (4:k) = 0 := by rw [show (4:k) = 2*2 by ring, hρ, zero_mul]
  cases n with
  | succ n =>
    have h0 : ρ l = 0 := by rw [hl,pow_succ',map_mul,map_mul,map_ofNat,h4,zero_mul,zero_mul]
    cases m with
    | succ m =>
      have h := congrArg ρ hr
      simp only [pow_succ',map_sub,map_mul,map_one,map_ofNat,h0,h4,zero_mul,sub_zero] at h
      exact (one_ne_zero h).elim
    | zero =>
      rw [pow_zero,one_mul] at hr
      have h : ρ dv = 0 := by
        apply digit_one_sub_four h2 hρ (4^n*u) (σ := σ)
        rw [← mul_assoc, ← pow_succ', ← hl, hr]
        exact he
      rw [hp,h,map_sub,map_pow,h0]
      ring
  | zero =>
    rw [pow_zero,one_mul] at hl
    cases m with
    | zero =>
      rw [pow_zero,one_mul] at hr
      have h : u-u^2 = u*v := by rw [← hr,hl]; ring
      rw [hl,h]
      exact digit_half h2 hρ h hb hd hu
    | succ m =>
      have h1 : ρ l = 1 := by
        have h := congrArg ρ hr
        rw [pow_succ',map_sub,map_one,map_mul,map_mul,map_ofNat,h4,zero_mul,zero_mul] at h
        exact (sub_eq_zero.mp h).symm
      have h : ρ du = 0 := by
        apply digit_one_sub_four h2 hρ (4^m*v) (σ := σ)
        rw [← mul_assoc, ← pow_succ', ← hr, sub_sub_cancel, hl]
        exact hd
      rw [h,map_sub,map_pow,h1]
      ring
end FirstPrimes.DyadicHalf
