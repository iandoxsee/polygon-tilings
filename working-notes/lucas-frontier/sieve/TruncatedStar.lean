import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Nilpotent.Basic

/-! In a truncated polynomial ring, a zero self-product under the
substitution x ↦ x/(1+x) forces the upper half of the x-adic filtration.
No cancellation by a zero divisor is needed. -/
namespace FirstPrimes.TruncatedStar

section Abstract
variable {R : Type*} [CommRing R]

/-- Each division of v by x gives two powers of x in the product.
The reserve exponent e keeps us in the same truncated ring throughout. -/
theorem descend (x : R) (locality : ∀ v : R, ¬IsUnit v → x ∣ v)
    (s : R →+* R) (hs : s x ∣ x) (k e : ℕ) (v : R)
    (hz : x^(e+2*k) = 0) (hv : x^e * (v * s v) = 0) :
    x^(e+k) * v = 0 := by
  induction k generalizing e v with
  | zero => rw [add_zero]; simp only [mul_zero,add_zero] at hz; rw [hz,zero_mul]
  | succ k ih =>
    by_cases hu : IsUnit v
    · have h := (hu.mul (hu.map s)).mul_left_eq_zero.mp hv
      rw [pow_add,h,zero_mul,zero_mul]
    obtain ⟨w,rfl⟩ := locality v hu
    obtain ⟨u,he⟩ := hs
    have hprod : x^(e+2) * (w * s w) = 0 := by
      rw [map_mul] at hv
      calc
        _ = x^e * ((x*w) * (s x * s w)) * u := by
          rw [pow_add,pow_two,show x*x=x*(s x*u) by rw [← he]]
          ring
        _ = 0 := by rw [hv,zero_mul]
    have h := ih (e+2) w (by rw [show e+2+2*k=e+2*(k+1) by omega,hz]) hprod
    rw [← mul_assoc,← pow_succ,show e+k.succ+1=e+2+k by omega,h]

theorem annihilate (x : R) (locality : ∀ v : R, ¬IsUnit v → x ∣ v)
    (s : R →+* R) (hs : s x ∣ x) (m : ℕ) (v : R)
    (hz : x^(2*m) = 0) (hv : v * s v = 0) : x^m * v = 0 := by
  simpa using descend x locality s hs m 0 v (by simpa using hz) (by simp [hv])
end Abstract

open Polynomial
variable {K : Type*} [Field K]
noncomputable section

def truncIdeal (K : Type*) [Field K] (n : ℕ) : Ideal K[X] := Ideal.span {X^n}

abbrev Trunc (K : Type*) [Field K] (n : ℕ) := K[X] ⧸ truncIdeal K n

def x (K : Type*) [Field K] (n : ℕ) : Trunc K n := Ideal.Quotient.mk (truncIdeal K n) X

variable {n : ℕ}
theorem nil : (x K n)^n = 0 := by
  rw [x,← map_pow,Ideal.Quotient.eq_zero_iff_mem,truncIdeal,Ideal.mem_span_singleton]

theorem nonunit (v : Trunc K n) (hv : ¬IsUnit v) : x K n ∣ v := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective v
  let π := Ideal.Quotient.mk (truncIdeal K n)
  by_cases h : f.coeff 0 = 0
  · obtain ⟨g,e⟩ := X_dvd_iff.mpr h
    exact ⟨π g, by rw [e,map_mul]; rfl⟩
  obtain ⟨g,e⟩ := X_dvd_iff.mpr (show (f-C (f.coeff 0)).coeff 0 = 0 by simp)
  exfalso
  apply hv
  have hC : IsUnit (π (C (f.coeff 0))) := ((isUnit_iff_ne_zero.mpr h).map C).map π
  have hN : IsNilpotent (π X * π g) := by
    refine ⟨n,?_⟩
    rw [mul_pow,show (π X)^n = 0 from nil, zero_mul]
  change IsUnit (π f)
  rw [sub_eq_iff_eq_add.mp e,map_add,map_mul]
  exact hN.isUnit_add_right_of_commute hC (Commute.all _ _)

def shifted (K : Type*) [Field K] (n : ℕ) : Trunc K n :=
  let h : IsNilpotent (x K n) := ⟨n,nil⟩
  x K n * ↑h.isUnit_one_add.unit⁻¹

theorem shifted_eq : shifted K n * (1+x K n) = x K n := by
  let h : IsNilpotent (x K n) := ⟨n,nil⟩
  unfold shifted
  rw [mul_assoc,mul_comm _ (1+x K n),h.isUnit_one_add.mul_val_inv,mul_one]

/-- Apply the coefficient endomorphism and substitute x/(1+x).
The coefficient map need not be an involution. -/
def starMap (σ : K →+* K) (n : ℕ) : Trunc K n →+* Trunc K n :=
  let π := Ideal.Quotient.mk (truncIdeal K n)
  let f := eval₂RingHom (π.comp (C.comp σ)) (shifted K n)
  Ideal.Quotient.lift (truncIdeal K n) f (by
    intro a ha
    rw [truncIdeal,Ideal.mem_span_singleton] at ha
    obtain ⟨b,rfl⟩ := ha
    have hx : f X = shifted K n := eval₂_X _ _
    rw [map_mul,map_pow,hx,shifted,mul_pow,nil,zero_mul,zero_mul])

theorem star_x (σ : K →+* K) :
    starMap σ n (x K n) * (1+x K n) = x K n := by
  have hx : starMap σ n (x K n) = shifted K n := by
    unfold x starMap
    rw [Ideal.Quotient.lift_mk]
    exact eval₂_X _ _
  rw [hx,shifted_eq]

theorem star_constant (σ : K →+* K) (a : K) :
    let π := Ideal.Quotient.mk (truncIdeal K n)
    starMap σ n (π (C a)) = π (C (σ a)) := by
  unfold starMap
  dsimp only
  rw [Ideal.Quotient.lift_mk]
  exact eval₂_C _ _

theorem half (σ : K →+* K) (m : ℕ) (v : Trunc K (2*m))
    (hv : v * starMap σ (2*m) v = 0) : (x K (2*m))^m * v = 0 :=
  annihilate _ nonunit _ ⟨_, (star_x σ).symm⟩ _ _ nil hv

theorem dyadic_half (σ : K →+* K) (a : ℕ) (v : Trunc K (2^(a+1)))
    (hv : v * starMap σ (2^(a+1)) v = 0) : (x K (2^(a+1)))^(2^a) * v = 0 :=
  annihilate _ nonunit _ ⟨_, (star_x σ).symm⟩ _ _
    (by rw [← pow_succ',nil]) hv

theorem half_dvd (m : ℕ) (v : Trunc K (2*m)) (hv : (x K (2*m))^m * v = 0) :
    (x K (2*m))^m ∣ v := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective v
  unfold x at hv
  rw [← map_pow,← map_mul,Ideal.Quotient.eq_zero_iff_mem,truncIdeal,
      Ideal.mem_span_singleton,two_mul,pow_add] at hv
  obtain ⟨g,eq⟩ := hv
  rw [mul_assoc] at eq
  have he := mul_left_cancel₀ (pow_ne_zero m X_ne_zero) eq
  refine ⟨Ideal.Quotient.mk _ g,?_⟩
  rw [he,map_mul,map_pow]
  rfl

theorem zero_iff (σ : K →+* K) (m : ℕ) (v : Trunc K (2*m)) :
    v * starMap σ (2*m) v = 0 ↔ (x K (2*m))^m ∣ v := by
  constructor
  · intro hv
    exact half_dvd _ _ (half σ m v hv)
  · rintro ⟨w,rfl⟩
    have hx : starMap σ (2*m) (x K (2*m)) = shifted K (2*m) := by
      unfold x starMap
      rw [Ideal.Quotient.lift_mk]
      exact eval₂_X _ _
    rw [map_mul,map_pow,hx,shifted,mul_pow]
    have h := nil (K := K) (n := 2*m)
    rw [pow_mul',pow_two] at h
    rw [mul_mul_mul_comm,← mul_assoc _ _ (_ ^ m),h,zero_mul,zero_mul]

theorem tiny (σ : K →+* K) (v : Trunc K 1)
    (hv : v * starMap σ 1 v = 0) : v = 0 := by
  by_cases h : IsUnit v
  · exact (h.map (starMap σ 1)).mul_left_eq_zero.mp hv
  obtain ⟨w,rfl⟩ := nonunit v h
  have hz : x K 1 = 0 := by simpa using (nil (K := K) (n := 1))
  rw [hz,zero_mul]

theorem two_zero [CharP K 2] : (2 : Trunc K n) = 0 := by
  have h := congrArg ((Ideal.Quotient.mk (truncIdeal K n)).comp C) (CharP.cast_eq_zero K 2)
  simpa using h

theorem star_generator [CharP K 2] (σ : K →+* K) :
    starMap σ n (1+x K n) * (1+x K n) = 1 := by
  rw [map_add,map_one,add_mul,one_mul,star_x,add_assoc,← two_mul,two_zero,zero_mul,add_zero]

theorem half_turn [CharP K 2] (σ : K →+* K) (a : ℕ) (v : Trunc K (2^(a+1)))
    (hv : v * starMap σ (2^(a+1)) v = 0) :
    (1 + x K (2^(a+1)))^(2^a) * v = v := by
  have hz := two_zero (K := K) (n := 2^(a+1))
  have hpow (z : Trunc K (2^(a+1))) (i : ℕ) :
      (1+z)^(2^i) = 1+z^(2^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ 2 i,pow_mul,ih,add_sq,hz,zero_mul,zero_mul,add_zero,one_pow,pow_mul]
  rw [hpow,add_mul,one_mul,dyadic_half σ a v hv,add_zero]

end
end FirstPrimes.TruncatedStar
#print axioms FirstPrimes.TruncatedStar.annihilate
#print axioms FirstPrimes.TruncatedStar.star_x
#print axioms FirstPrimes.TruncatedStar.star_constant
#print axioms FirstPrimes.TruncatedStar.half
#print axioms FirstPrimes.TruncatedStar.dyadic_half
#print axioms FirstPrimes.TruncatedStar.zero_iff
#print axioms FirstPrimes.TruncatedStar.half_turn
#print axioms FirstPrimes.TruncatedStar.tiny
#print axioms FirstPrimes.TruncatedStar.star_generator
