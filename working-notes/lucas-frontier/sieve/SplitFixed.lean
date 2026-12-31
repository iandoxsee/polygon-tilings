import SplitUnitary

/-! Descent to a fixed subring in §2 of split-four.md.
Multiplying a Bézout identity by its conjugate gives invariant coefficients,
so no division by two and no assumption about the relative trace are needed.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitProduct
open FirstPrimes.CyclotomicValuation FirstPrimes.SplitLucas FirstPrimes.SplitReturn

variable {R F : Type} [CommRing R] [CommRing F] {a b A : F}
    {Z W v : R} {P Q : ℤ} {n : ℕ}

theorem coprime_fixed (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ u : F, i u = x)
    (cop : IsCoprime (i a) (i b)) : IsCoprime a b := by
  obtain ⟨u,v,eq⟩ := cop
  have fa := (fixed _).mpr ⟨a,rfl⟩
  have fb := (fixed _).mpr ⟨b,rfl⟩
  have eq' := congrArg bar eq
  rw [map_add,map_mul,map_mul,fa,fb,map_one] at eq'
  obtain ⟨x,hx⟩ := (fixed (u * bar u)).mp (by rw [map_mul,inv u,mul_comm])
  obtain ⟨y,hy⟩ := (fixed (u * bar v + v * bar u)).mp (by
    rw [map_add,map_mul,map_mul,inv u,inv v]
    ring)
  obtain ⟨z,hz⟩ := (fixed (v * bar v)).mp (by rw [map_mul,inv v,mul_comm])
  refine ⟨x*a+y*b,z*b,inj ?_⟩
  rw [map_add,map_mul,map_mul,map_add,map_mul,map_mul,map_mul,hx,hy,hz,map_one]
  calc
    _ = (u*i a+v*i b)*(bar u*i a+bar v*i b) := by ring
    _ = _ := by rw [eq,eq',one_mul]

variable [IsDomain R]

theorem unitary_fixed (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ u : F, i u = x)
    {D : R} (nz : i b ≠ 0) (eq : i b = i a * D) (cop : IsCoprime (i a) D) :
    ∃ d : F, b = a*d ∧ IsCoprime a d := by
  have ne := (mul_ne_zero_iff.mp (eq ▸ nz : i a * D ≠ 0)).1
  have h := congrArg bar eq
  rw [map_mul,(fixed _).mpr ⟨a,rfl⟩,(fixed _).mpr ⟨b,rfl⟩] at h
  have f := mul_left_cancel₀ ne (h.symm.trans eq)
  obtain ⟨d,rfl⟩ := (fixed _).mp f
  exact ⟨d,inj (by rw [map_mul,eq]),coprime_fixed i inj bar inv fixed cop⟩

variable [CharZero R]

theorem failure_fixed_nat (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hw : Z*W = 1) (hz : IsPrimitiveRoot (Z^2) n)
    (ha : i A = (P:R)+v*(Z+W)) :
    ∃ (d : F) (y : ℕ), 0 < y ∧ (signedPart P (-Q) n).natAbs = y^2 ∧
      A*d=(y:F)^2 ∧ IsCoprime A d := by
  obtain ⟨D,eq,cop⟩ := failure_unitary co hp hd hq hn fail hv hw hz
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

theorem failure_fixed (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hw : Z*W = 1) (hz : IsPrimitiveRoot (Z^2) n)
    (ha : i A = (P:R)+v*(Z+W)) :
    ∃ d y : F, A*d=y^2 ∧ IsCoprime A d := by
  obtain ⟨d,y,_,_,eq,cop⟩ := failure_fixed_nat i inj bar inv fixed co hp hd hq hn fail hv hw hz ha
  exact ⟨d,y,eq,cop⟩

#print axioms coprime_fixed
#print axioms failure_fixed_nat
#print axioms failure_fixed
end FirstPrimes.SplitProduct
