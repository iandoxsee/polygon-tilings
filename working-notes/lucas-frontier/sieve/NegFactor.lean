import SplitFixed

/-! A unitary factor for the discriminant splitting of a Lucas block.
Using the difference instead of the sum in the half-factor permits
imaginary square roots of Q. No gcd condition on the discriminant
is needed beyond coprimality of P and Q.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitProduct
open Finset FirstPrimes.CyclotomicValuation FirstPrimes.SplitLucas FirstPrimes.SplitReturn

variable {R F : Type} [CommRing R] [CommRing F] [IsDomain R]
    {Z W v w : R} {A : F} {P Q : ℤ} {n : ℕ}

theorem neg_split_identity (hn : 0 < n) (hv : v^2 = (Q:R)) (hdw : w^2 = (P:R)^2 - 4*(Q:R)) (hw : Z*W = 1)
    (hz : IsPrimitiveRoot (Z^2) n) :
    block P Q n (Z^2) = (w+v*(Z-W))*(w-v*(Z-W)) := by
  rw [block,square_rev hn hw hz,← hv]
  rw [← sq_sub_sq,hdw,← hv]
  linear_combination -2*v^2*hw

theorem neg_cop_pair (hn : 2 < n) (hw : Z*W = 1) (hz : IsPrimitiveRoot (Z^2) n)
    (an : IsCoprime (w+v*(Z-W)) (n:R))
    (a2 : IsCoprime (w+v*(Z-W)) 2)
    (av : IsCoprime (w+v*(Z-W)) v) :
    IsCoprime (w+v*(Z-W)) (w-v*(Z-W)) := by
  have h : 0 < n := by omega
  obtain ⟨b,eb⟩ := difference_dvd h hz (rev_root h hz) (rev_ne hn hz).symm
  rw [eb] at an
  have cd := an.of_mul_right_left
  rw [square_rev h hw hz,sq_sub_sq] at cd
  have k := ((a2.mul_right av).mul_right cd.of_mul_right_right).neg_right.add_mul_left_right 1
  convert k using 1
  ring

variable [CharZero R]

/-- The selected factor and its complement generate the unit ideal,
for any choice of primitive root and either square root of Q. -/
theorem neg_failure_unitary (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hdw : w^2 = (P:R)^2 - 4*(Q:R)) (hw : Z*W = 1) (hz : IsPrimitiveRoot (Z^2) n) :
    ∃ D : R, (signedPart P (-Q) n : R) = (w+v*(Z-W))*D ∧
      IsCoprime (w+v*(Z-W)) D := by
  have h : 0 < n := by omega
  have cp := Int.isCoprime_iff_gcd_eq_one.mpr co
  obtain ⟨t,good,prod⟩ := chosen_pair cp hp hd (by omega) hz
  have eq := neg_split_identity (P := P) h hv hdw hw hz
  rw [eq,mul_assoc] at prod
  refine ⟨_,prod,?_⟩
  have c := failure_coprime_cast (R := R) co hp hd hq hn fail
  rw [prod] at c
  have an := c.of_mul_left_left.of_mul_right_right
  have a2 := c.of_mul_left_left.of_mul_right_left
  have pv : IsCoprime (P:R) (Q:R) := cp.map (Int.castRingHom R)
  have wc := (pv.pow_left (m:=2)).add_mul_right_left (-4)
  rw [show (P:R)^2 + -4*(Q:R) = w^2 by rw [hdw]; ring,← hv,sq,sq] at wc
  have av := wc.of_mul_left_left.of_mul_right_left.add_mul_left_left (Z-W)
  apply (neg_cop_pair (by omega) hw hz an a2 av).mul_right
  apply IsCoprime.prod_right
  intro y hy
  obtain ⟨r,e,f⟩ := good y hy
  exact cop_block h hz r e f an (by rw [← hv]; exact av.pow_right) ⟨_,eq⟩

theorem neg_failure_fixed_nat (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hdw : w^2 = (P:R)^2 - 4*(Q:R)) (hw : Z*W = 1) (hz : IsPrimitiveRoot (Z^2) n)
    (ha : i A = w+v*(Z-W)) :
    ∃ (d : F) (y : ℕ), 0 < y ∧ (signedPart P (-Q) n).natAbs = y^2 ∧
      A*d=(y:F)^2 ∧ IsCoprime A d := by
  obtain ⟨D,eq,cop⟩ := neg_failure_unitary co hp hd hq hn fail hv hdw hw hz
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

theorem neg_failure_fixed (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hdw : w^2 = (P:R)^2 - 4*(Q:R)) (hw : Z*W = 1) (hz : IsPrimitiveRoot (Z^2) n)
    (ha : i A = w+v*(Z-W)) :
    ∃ d y : F, A*d=y^2 ∧ IsCoprime A d := by
  obtain ⟨d,y,_,_,eq,cop⟩ := neg_failure_fixed_nat i inj bar inv fixed co hp hd hq hn fail hv hdw hw hz ha
  exact ⟨d,y,eq,cop⟩

#print axioms neg_failure_unitary
#print axioms neg_failure_fixed_nat
#print axioms neg_failure_fixed
end FirstPrimes.SplitProduct
