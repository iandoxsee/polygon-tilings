import FirstPrimes.ExplicitComparison
import FirstPrimes.LinearIdeal

/-! Cyclic quotients and the reference square in a monogenic order.
No ideal factorization or maximal order hypothesis is needed. -/
namespace FirstPrimes.TraceQuotient
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.TraceUnits
open FirstPrimes.ExplicitComparison Ideal
variable {R : Type} [CommRing R] {θ : R} {D : ℕ} {b v t P C : ℤ}

theorem primitive (h : Admissible P C) (a : ℕ) : IsCoprime (B P C a) (coeff C a) := by
  have c := LinearIdeal.companion P C h.cop (V P C) rfl (fun j => V.eq_3 _ _ j)
    (2^(a-1)*2) (by positivity)
  unfold B coeff
  split
  · exact c
  · exact c.neg_right.pow_right

theorem cyclic (gen : Algebra.adjoin ℤ ({θ} : Set R) = ⊤)
    (cop : IsCoprime b v) (I : Ideal R) [Finite (R ⧸ I)] (hb : (b:R)+v*θ ∈ I)
    (size : Nat.card (R ⧸ I) = D) : Nonempty ((R ⧸ I) ≃+* ZMod D) := by
  have sur := LinearIdeal.cyclic θ gen b v cop I hb
  let n := ringChar (R ⧸ I)
  let f := ZMod.castHom (dvd_refl n) (R ⧸ I)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨z,hz⟩ := sur x
    exact ⟨z,(map_intCast f z).trans hz⟩
  let e := RingEquiv.ofBijective f ⟨ZMod.castHom_injective _,hf⟩
  have eq : D=n := size.symm.trans ((Nat.card_congr e.symm.toEquiv).trans (Nat.card_zmod n))
  rw [eq];exact ⟨e.symm⟩

theorem root (f : R →+* ZMod D) (cop : IsCoprime b v) (hb : f ((b:R)+v*θ)=0)
    (ht : b+v*t ≡ 0 [ZMOD (D:ℤ)]) : f θ = t := by
  rw [map_add,map_mul,map_intCast,map_intCast] at hb
  rw [← ZMod.intCast_eq_intCast_iff] at ht
  push_cast at ht
  have unit : IsUnit (v:ZMod D) := by
    obtain ⟨c,d,h⟩ := cop
    refine isUnit_iff_exists_inv'.mpr ⟨d-c*f θ,?_⟩
    have w := congrArg (Int.castRingHom (ZMod D)) h
    simp only [map_add,map_mul,map_one,Int.coe_castRingHom] at w
    linear_combination w - (c:ZMod D)*hb
  exact unit.mul_right_inj.mp (add_left_cancel (hb.trans ht.symm))

def value (θ : R) (x u : ℤ) :=
  (u.sign:R) * (1 + ∑ j ∈ Finset.range (u.natAbs/2), V θ (-1) (x.natAbs*(j+1)))

theorem mapV {S : Type} [CommRing S] (g : R →+* S) (a : R) (n : ℕ) :
    g (V a (-1) n) = V (g a) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [V,map_ofNat]
  | one => simp [V]
  | more n ih jh =>
    rw [V.eq_3,V.eq_3 _ _ n]
    simp only [map_add,map_mul,map_neg,map_one,jh,ih]

theorem evaluate (f : R →+* ZMod D) (r : f θ = t) (x u : ℤ) :
    f (value θ x u) = (E t x u:ZMod D) := by
  have c (n : ℕ) : (↑(V t (-1) n):ZMod D) = V (t:ZMod D) (-1) n :=
    mapV (Int.castRingHom (ZMod D)) t n
  simp only [value,E,map_mul,map_add,map_intCast,map_one,map_sum,mapV,r,
    Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_sum,c]

theorem conjugate (gen : Algebra.adjoin ℤ ({θ} : Set R) = ⊤)
    (s : R ≃+* R) (hs : s (-1-θ)=(θ-1)*(-1-θ)) (f : R →+* ZMod D)
    (hf : f (-1-θ) = 0) (z : R) : f (z*s.symm z) = (f z)^2 := by
  have same (y : R) : f (s y)=f y := by
    have b : f (s (-1-θ)) = 0 := by rw [hs,map_mul,hf,mul_zero]
    rw [map_sub,map_neg,map_one] at hf
    simp only [map_sub,map_neg,map_one] at b
    have ht : f (s θ)=f θ := by linear_combination hf - b
    have hy : y ∈ Algebra.adjoin ℤ ({θ} : Set R) := by rw [gen];trivial
    induction hy using Algebra.adjoin_induction with
    | mem w hw => obtain rfl := Set.mem_singleton_iff.mp hw;exact ht
    | algebraMap => simp
    | add _ _ _ _ ih jh => rw [map_add,map_add,ih,jh,map_add]
    | mul _ _ _ _ ih jh => rw [map_mul,map_mul,ih,jh,map_mul]
  have e := same (s.symm z)
  rw [s.apply_symm_apply] at e
  rw [map_mul,← e,sq]

theorem residue (h : Admissible P C) (a : ℕ) : 4 ∣ B P C a + 1 := by
  obtain ⟨k,hk⟩ := EarlyResidue.odd_trace h (a-1)
  obtain ⟨l,hl⟩ := (show Odd ((-C)^(2^(a-1))) from h.oddC.neg.pow)
  rw [B,doubling,hk,hl]
  exact ⟨k*k+k-l,by ring⟩

def reference (θ : R) (both : Bool) := if both then -1-θ else θ-1

theorem modFour (h : Admissible P C) (a : ℕ) (θ : R) :
    (4:R) ∣ (B P C a:R) + coeff C a*θ - reference θ (decide (coeff C a % 4 = 3)) := by
  obtain ⟨k,hk⟩ := residue h a
  have c : Odd (coeff C a) := by
    unfold coeff
    split
    · exact h.oddC
    · exact h.oddC.neg.pow
  have hz : (B P C a:R) + 1 = 4*(k:R) := by simpa using congrArg (Int.castRingHom R) hk
  rw [Int.odd_iff] at c
  unfold reference
  split
  next e =>
    have hh := of_decide_eq_true e
    obtain ⟨l,hl⟩ : 4 ∣ coeff C a + 1 := by omega
    have hc : (coeff C a:R) + 1 = 4*(l:R) := by simpa using congrArg (Int.castRingHom R) hl
    exact ⟨k+l*θ,by linear_combination hz + θ*hc⟩
  next e =>
    have hh : coeff C a % 4 ≠ 3 := fun eq => e (decide_eq_true eq)
    obtain ⟨l,hl⟩ : 4 ∣ coeff C a - 1 := by omega
    have hc : (coeff C a:R) - 1 = 4*(l:R) := by simpa using congrArg (Int.castRingHom R) hl
    exact ⟨k+l*θ,by linear_combination hz + θ*hc⟩

theorem dyadic (h : Admissible P C) (a : ℕ) (θ z y : R) (lin : R →+ ℤ) :
    lin (((B P C a:R) + coeff C a*θ)*z*y^2) ≡
      lin (reference θ (decide (coeff C a % 4 = 3))*z*y^2) [ZMOD 4] := by
  obtain ⟨k,hk⟩ := modFour h a θ
  symm
  rw [Int.modEq_iff_dvd,← map_sub,← sub_mul,← sub_mul,hk,mul_assoc,mul_assoc]
  refine ⟨lin (k*(z*y^2)),?_⟩
  rw [show (4:R)*(k*(z*y^2)) = (4:ℤ) • (k*(z*y^2)) by simp,map_zsmul]
  simp

end FirstPrimes.TraceQuotient
