import SplitFixed

/-! Splitting a half-factor a second time. This works in any integral
domain containing the indicated radicals. The companion is coprime by
the difference of fourth powers, even at repeated primes of the index.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitProduct
open FirstPrimes.CyclotomicValuation FirstPrimes.SplitLucas FirstPrimes.SplitReturn

variable {R F : Type} [CommRing R] [CommRing F] [IsDomain R]
    {Y Y' v u w : R} {A : F} {P Q : ℤ} {n : ℕ}

omit [IsDomain R] in
theorem high_split_identity (hu : u^2 = v) (hw : w^2 = (P:R)+2*v) (hy : Y*Y' = 1) :
    (P:R) + (-v)*(Y^2+Y'^2) = (w+u*(Y+Y'))*(w-u*(Y+Y')) := by
  rw [← sq_sub_sq,hw,mul_pow,hu]
  linear_combination 2*v*hy

theorem high_cop_pair (hn : 2 < n) (hy : Y*Y' = 1) (hz : IsPrimitiveRoot ((Y^2)^2) n)
    (an : IsCoprime (w+u*(Y+Y')) (n:R))
    (a2 : IsCoprime (w+u*(Y+Y')) 2)
    (au : IsCoprime (w+u*(Y+Y')) u) :
    IsCoprime (w+u*(Y+Y')) (w-u*(Y+Y')) := by
  have h : 0 < n := by omega
  have sy : Y^2*Y'^2 = 1 := by rw [← mul_pow,hy,one_pow]
  have cd := an.of_isCoprime_of_dvd_right
    (difference_dvd h hz (rev_root h hz) (rev_ne hn hz).symm)
  rw [square_rev h sy hz,sq_sub_sq,sq_sub_sq] at cd
  have cx := cd.of_mul_right_right.of_mul_right_left
  have k := ((a2.mul_right au).mul_right cx).neg_right.add_mul_left_right 1
  convert k using 1
  ring

variable [CharZero R]

theorem high_failure_unitary (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hu : u^2 = v) (hw : w^2 = (P:R)+2*v)
    (hy : Y*Y' = 1) (hz : IsPrimitiveRoot ((Y^2)^2) n) :
    ∃ D : R, (signedPart P (-Q) n : R) = (w+u*(Y+Y'))*D ∧
      IsCoprime (w+u*(Y+Y')) D := by
  have sy : Y^2*Y'^2 = 1 := by rw [← mul_pow,hy,one_pow]
  obtain ⟨E,eq,cop⟩ := failure_unitary co hp hd hq hn fail
    (show (-v)^2 = (Q:R) by rw [neg_sq,hv]) sy hz
  have fact := high_split_identity hu hw hy
  rw [fact,mul_assoc] at eq
  rw [fact] at cop
  refine ⟨_,eq,IsCoprime.mul_right ?_ cop.of_mul_left_left⟩
  have c := failure_coprime_cast (R := R) co hp hd hq hn fail
  rw [eq] at c
  have pv : IsCoprime (P:R) (Q:R) := (Int.isCoprime_iff_gcd_eq_one.mpr co).map (Int.castRingHom R)
  rw [← hv,sq] at pv
  have wc := pv.of_mul_right_left.add_mul_right_left 2
  rw [← hw,← hu,sq,sq] at wc
  exact high_cop_pair (by omega) hy hz c.of_mul_left_left.of_mul_right_right
    c.of_mul_left_left.of_mul_right_left
    (wc.of_mul_left_left.of_mul_right_left.add_mul_left_left (Y+Y'))

theorem high_failure_fixed_nat (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hu : u^2 = v) (hw : w^2 = (P:R)+2*v)
    (hy : Y*Y' = 1) (hz : IsPrimitiveRoot ((Y^2)^2) n)
    (ha : i A = w+u*(Y+Y')) :
    ∃ (d : F) (y : ℕ), 0 < y ∧ (signedPart P (-Q) n).natAbs = y^2 ∧
      A*d=(y:F)^2 ∧ IsCoprime A d := by
  obtain ⟨D,eq,cop⟩ := high_failure_unitary co hp hd hq hn fail hv hu hw hy hz
  rw [← ha] at eq cop
  have out := outside co hp hd (dvd_trans (by decide) hq) (by omega) fail
  have ne : signedPart P (-Q) n ≠ 0 := fun z => out.1 (by rw [z]; exact dvd_zero _)
  have nz : i (signedPart P (-Q) n : F) ≠ 0 := by
    rw [map_intCast]
    exact Int.cast_ne_zero.mpr ne
  obtain ⟨d,ed,cd⟩ := unitary_fixed i inj bar inv fixed nz (by rwa [map_intCast]) cop
  obtain ⟨y,ey⟩ := failure_square_complete co hp hd hq hn fail
  have py : 0 < y := Nat.pos_of_ne_zero fun z => (Int.natAbs_ne_zero.mpr ne)
    (by rw [ey,z]; decide)
  have h : (((|signedPart P (-Q) n|):ℤ):F) = (y:F)^2 := by
    rw [← Int.natCast_natAbs,ey]
    push_cast
    rfl
  rcases lt_or_gt_of_ne ne with neg|pos
  · rw [abs_of_neg neg,Int.cast_neg,ed,← mul_neg] at h
    exact ⟨-d,y,py,ey,h,cd.neg_right⟩
  · rw [abs_of_pos pos,ed] at h
    exact ⟨d,y,py,ey,h,cd⟩

theorem high_failure_fixed (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hu : u^2 = v) (hw : w^2 = (P:R)+2*v)
    (hy : Y*Y' = 1) (hz : IsPrimitiveRoot ((Y^2)^2) n)
    (ha : i A = w+u*(Y+Y')) :
    ∃ d y : F, A*d=y^2 ∧ IsCoprime A d := by
  obtain ⟨d,y,_,_,eq,cop⟩ := high_failure_fixed_nat i inj bar inv fixed co hp hd hq hn fail hv hu hw hy hz ha
  exact ⟨d,y,eq,cop⟩

#print axioms high_failure_unitary
#print axioms high_failure_fixed_nat
#print axioms high_failure_fixed
end FirstPrimes.SplitProduct
