import NegFactor

/-! The even companion index uses the primitive root −Z², so that
the square root now belongs to −Q. Both splittings share the same
coprimality and descent argument.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitProduct
open FirstPrimes.CyclotomicValuation FirstPrimes.SplitLucas FirstPrimes.SplitReturn

variable {R F : Type} [CommRing R] [CommRing F]
    {Z W v w G : R} {A : F} {P Q : ℤ} {n : ℕ}

theorem even_prim [CharZero R] {m : ℕ} (om : Odd m) (h : IsPrimitiveRoot Z m) :
    IsPrimitiveRoot (-(Z^2)) (2*m) := by
  have c := Nat.coprime_two_left.mpr om
  have r : (-(Z^2))^m = -1 := by rw [om.neg_pow,(h.pow_of_coprime 2 c).pow_eq_one]
  constructor
  · rw [mul_comm,pow_mul,r,neg_sq,one_pow]
  intro k e
  apply c.mul_dvd_of_dvd_of_dvd
  · apply (IsPrimitiveRoot.neg_one (R:=R) 0 (by decide)).dvd_of_pow_eq_one
    rw [← r,pow_right_comm,e,one_pow]
  · have u := (h.pow_of_coprime 2 c).pow_of_coprime 2 c
    apply u.dvd_of_pow_eq_one
    rw [← neg_sq (Z^2),pow_right_comm,e,one_pow]

variable [IsDomain R]

theorem even_rev (hn : 0 < n) (hw : Z*W = 1) (hz : IsPrimitiveRoot (-(Z^2)) n) :
    rev n (-(Z^2)) = -(W^2) := by
  apply mul_right_cancel₀ (hz.ne_zero hn.ne')
  rw [rev_mul hn hz,neg_mul_neg,mul_comm (W^2),← mul_pow,hw,one_pow]

variable [CharZero R]

/-- Both Z+W and Z−W divide the difference of the paired roots up
to sign. At a failure this makes either choice coprime to the selected
half-factor, and hence separates the two halves. -/
private theorem even_common (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = -(Q:R)) (hw : Z*W = 1) (hz : IsPrimitiveRoot (-(Z^2)) n)
    (ha : i A = w+v*G) (cg : G = Z-W ∨ G = Z+W)
    (cw : IsCoprime w (Q:R))
    (split : block P Q n (-(Z^2)) = (w+v*G)*(w-v*G)) :
    ∃ (d : F) (y : ℕ), 0 < y ∧ (signedPart P (-Q) n).natAbs = y^2 ∧
      A*d=(y:F)^2 ∧ IsCoprime A d := by
  have h : 0 < n := by omega
  obtain ⟨t,good,prod⟩ := chosen_pair (Int.isCoprime_iff_gcd_eq_one.mpr co) hp hd (by omega) hz
  rw [split,mul_assoc] at prod
  have c := failure_coprime_cast (R := R) co hp hd hq hn fail
  rw [prod] at c
  have an := c.of_mul_left_left.of_mul_right_right
  have a2 := c.of_mul_left_left.of_mul_right_left
  have wc := cw.neg_right
  rw [←hv,sq] at wc
  have av := wc.of_mul_right_left.add_mul_left_left G
  have aq : IsCoprime (w+v*G) (Q:R) := by
    have e : IsCoprime (w+v*G) (v^2) := av.pow_right
    rw [hv] at e
    simpa only [neg_neg] using e.neg_right
  have cd := an.of_isCoprime_of_dvd_right (difference_dvd h hz
    (rev_root h hz) (rev_ne (by omega) hz).symm)
  rw [even_rev h hw hz,neg_sub_neg,← neg_sub,sq_sub_sq] at cd
  have ce := cd.neg_right
  rw [neg_neg] at ce
  have ag : IsCoprime (w+v*G) G := by
    rcases cg with rfl|rfl
    · exact ce.of_mul_right_right
    · exact ce.of_mul_right_left
  have pair : IsCoprime (w+v*G) (w-v*G) := by
    have k := ((a2.mul_right av).mul_right ag).neg_right.add_mul_left_right 1
    convert k using 1
    ring
  have rest := pair.mul_right (IsCoprime.prod_right (t:=t) (s:=block P Q n)
    (fun y hy => by
      obtain ⟨r,e,f⟩ := good y hy
      exact cop_block h hz r e f an aq ⟨_,split⟩))
  rw [← ha] at prod rest
  have out := outside co hp hd (dvd_trans (by decide) hq) (by omega) fail
  have ne : signedPart P (-Q) n ≠ 0 := fun z => out.1 (by rw [z]; exact dvd_zero _)
  have nz : i (signedPart P (-Q) n : F) ≠ 0 := by
    rw [map_intCast]
    exact Int.cast_ne_zero.mpr ne
  obtain ⟨d,ed,cd⟩ := unitary_fixed i inj bar inv fixed nz (by rwa [map_intCast]) rest
  obtain ⟨y,ey⟩ := failure_square_complete co hp hd hq hn fail
  have py : 0 < y := Nat.pos_of_ne_zero fun z => (Int.natAbs_ne_zero.mpr ne)
    (by rw [ey,z]; decide)
  have e : (((|signedPart P (-Q) n|):ℤ):F) = (y:F)^2 := by
    rw [← Int.natCast_natAbs,ey]
    push_cast
    rfl
  rcases lt_or_gt_of_ne ne with neg|pos
  · rw [abs_of_neg neg,Int.cast_neg,ed,← mul_neg] at e
    exact ⟨-d,y,py,ey,e,cd.neg_right⟩
  · rw [abs_of_pos pos,ed] at e
    exact ⟨d,y,py,ey,e,cd⟩

theorem even_pos_fixed_nat (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = -(Q:R)) (hw : Z*W = 1) (hz : IsPrimitiveRoot (-(Z^2)) n)
    (ha : i A = (P:R)+v*(Z-W)) :
    ∃ (d : F) (y : ℕ), 0 < y ∧ (signedPart P (-Q) n).natAbs = y^2 ∧
      A*d=(y:F)^2 ∧ IsCoprime A d := by
  have cp : IsCoprime (P:R) (Q:R) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr co).map (Int.castRingHom R)
  apply even_common i inj bar inv fixed co hp hd hq hn fail hv hw hz ha (.inl rfl) cp
  rw [block,even_rev (by omega) hw hz,←sq_sub_sq,mul_pow,hv]
  linear_combination 2*(Q:R)*hw

theorem even_neg_fixed_nat (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = -(Q:R)) (hdw : w^2 = (P:R)^2 - 4*(Q:R))
    (hw : Z*W = 1) (hz : IsPrimitiveRoot (-(Z^2)) n)
    (ha : i A = w+v*(Z+W)) :
    ∃ (d : F) (y : ℕ), 0 < y ∧ (signedPart P (-Q) n).natAbs = y^2 ∧
      A*d=(y:F)^2 ∧ IsCoprime A d := by
  have cp : IsCoprime (P:R) (Q:R) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr co).map (Int.castRingHom R)
  have wc := (cp.pow_left (m:=2)).add_mul_right_left (-4)
  rw [show (P:R)^2 + -4*(Q:R) = w^2 by rw [hdw]; ring,sq] at wc
  apply even_common i inj bar inv fixed co hp hd hq hn fail hv hw hz ha (.inr rfl) wc.of_mul_left_left
  rw [block,even_rev (by omega) hw hz,←sq_sub_sq,mul_pow,hv,hdw]
  linear_combination -2*(Q:R)*hw

#print axioms even_prim
#print axioms even_pos_fixed_nat
#print axioms even_neg_fixed_nat
end FirstPrimes.SplitProduct
