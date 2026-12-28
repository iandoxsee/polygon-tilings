import FirstPrimes.SineUnit

noncomputable section
namespace FirstPrimes.UnitPoly
open Polynomial FirstPrimes.PowerBasis FirstPrimes.SineUnit FirstPrimes.LatticeBridge
open FirstPrimes.TraceQuotient FirstPrimes.TraceUnits FirstPrimes.TracePlaces
open FirstPrimes.Lucas
variable {m k j : ℕ} {x u : ℤ}

def poly (m : ℕ) (both : Bool) (x u : ℤ) : ℤ[X] :=
  value X x u * if both then value X (x*↑((m+1)/2)) u else 1

theorem apply_value {R : Type} [CommRing R] (t : R) (x u : ℤ) :
    aeval t (value (X:ℤ[X]) x u) = value t x u := by
  have v (n : ℕ) : aeval t (V (X:ℤ[X]) (-1) n) = V t (-1) n := by
    have e := mapV (aeval t (R := ℤ)).toRingHom X n
    simpa using e
  simp only [value,map_mul,map_intCast,map_add,map_sum,map_one,v]

theorem apply_int (m : ℕ) (both : Bool) (x u t : ℤ) :
    aeval t (poly m both x u) = TraceUnits.eval t m both x u := by
  unfold poly TraceUnits.eval
  rw [map_mul,apply_value]
  cases both <;> simp only [if_true,Bool.false_eq_true,if_false,map_one,apply_value] <;> simp only [value,E,Int.cast_id]

theorem apply_sign (hm : 3<m) (o : Odd m) (hj : j ∈ places m) (nx : ¬(m:ℤ) ∣ x)
    (ou : Odd u) (cu : u.natAbs.Coprime m) (both : Bool) :
    tone (aeval (trace m j) (poly m both x u)) = bits m x u both j := by
  have a := signs hm hj nx ou cu
  have b := signs hm hj (half_nondiv nx o) ou cu
  cases both
  · simpa [poly,apply_value,bits] using a.2
  · rw [poly,if_pos rfl,map_mul,apply_value,apply_value,tone_mul a.1 b.1,a.2,b.2];rfl

def θ (s : Idx k ≃ ↥(places m)) := fun i => trace m (s i)
variable {s : Idx k ≃ ↥(places m)} {T : Z (Idx k)}

theorem det_value (h : Model (θ s) T) (x u : ℤ) :
    ((aeval T (value (X:ℤ[X]) x u)).det:ℝ) = ∏ i, value (θ s i) x u := by
  simpa only [apply_value] using detEigen h (eval_left _ _ _ h.root (value (X:ℤ[X]) x u))

theorem unit (hm : 3<m) (h : Model (θ s) T)
    (nx : ¬(m:ℤ) ∣ x) (ou : Odd u) (cu : u.natAbs.Coprime m) :
    IsUnit (aeval T (value (X:ℤ[X]) x u)).det := by
  obtain ⟨v,ov,a,e⟩ := SineUnit.inverse ou cu
  apply isUnit_iff_exists_inv.mpr
  refine ⟨(aeval T (value (X:ℤ[X]) (x*u) v)).det,?_⟩
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_mul,Int.cast_one,det_value h,det_value h,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => inv_value hm (s i).property nx ou ov e)

theorem unit_poly (hm : 3<m) (o : Odd m) (h : Model (θ s) T)
    (nx : ¬(m:ℤ) ∣ x) (ou : Odd u) (cu : u.natAbs.Coprime m) (both : Bool) :
    IsUnit (aeval T (poly m both x u)).det := by
  unfold poly
  rw [map_mul,Matrix.det_mul]
  apply (unit hm h nx ou cu).mul
  split
  · exact unit hm h (half_nondiv nx o) ou cu
  · simp

theorem three (w : ℕ) (hw : w%3=2) : V (-1:ℤ) (-1) w = -1 := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases h : w<3
    · rw [show w=2 by omega];decide
    obtain ⟨n,rfl⟩ : ∃ n, w=n+3 := ⟨w-3,by omega⟩
    have z := ih n (by omega) (by omega)
    rw [V.eq_3 _ _ (n+1),V.eq_3 _ _ n,z];ring

theorem ref_square (o : Odd m) (d : 3 ∣ m) (x u : ℤ) :
    aeval (-1:ℤ) (poly m true x u) = (E (-1) x u)^2 := by
  let w := (m+1)/2
  have hw : w%3=2 := by unfold w;rw [Nat.odd_iff] at o;omega
  rw [apply_int,TraceUnits.eval,if_pos rfl,sq]
  have e : E (-1) (x*w) u = E (-1) x u := by
    unfold E
    rw [Int.natAbs_mul,Int.natAbs_natCast,mul_comm x.natAbs w]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc,V_mul,three w hw]
    simp
  rw [show (m+1)/2=w from rfl,e]

end FirstPrimes.UnitPoly
