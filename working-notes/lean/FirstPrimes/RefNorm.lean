import FirstPrimes.UnitPoly

noncomputable section
namespace FirstPrimes.RefNorm
open FirstPrimes.PowerBasis FirstPrimes.UnitPoly FirstPrimes.LatticeBridge FirstPrimes.TracePlaces
open FirstPrimes.TraceQuotient Finset
open scoped Real
variable {m k j : ℕ} {x u : ℤ}

theorem prod_perm (o : Odd m) (g : ℕ → ℝ) :
    ∏ j ∈ places m, g j = ∏ j ∈ places m, g (dbl m j) := by
  have t := Nat.odd_iff.mp o
  have inj : Set.InjOn (dbl m) ↑(places m) := by
    intro i hi j hj e
    unfold dbl at e
    have := (mem_filter.mp hi).2.2
    have := (mem_filter.mp hj).2.2
    split_ifs at e <;> omega
  have im : (places m).image (dbl m) = places m := by
    apply eq_of_subset_of_card_le _ (card_image_iff.mpr inj).ge
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨_,co,l⟩ := mem_filter.mp hj
    have c := (Nat.coprime_two_right.mpr o).mul_right co
    unfold dbl
    split
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),c,by omega⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (Nat.coprime_self_sub_right l.le).mpr c,by omega⟩
  exact (congrArg (fun s => ∏ j ∈ s, g j) im.symm).trans (prod_image inj)


theorem doub (hm : 3<m) (hj : j ∈ places m) :
    trace m (dbl m j) = trace m j ^ 2 - 2 := by
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have a := (mem_filter.mp hj).2.2
  have f : Real.cos (2 * ang m (dbl m j)) = Real.cos (2 * (2*ang m j)) := by
    unfold dbl
    split
    · congr 1;unfold ang;push_cast;ring
    · rw [show 2*ang m (m-2*j) = 2*π-2*(2*ang m j) by
        unfold ang;rw [Nat.cast_sub a.le];push_cast;field_simp]
      rw [Real.cos_two_pi_sub]
  rw [trace,f,Real.cos_two_mul,trace];ring

theorem left_unit (hm : 3<m) (o : Odd m) :
    (∏ j ∈ places m, ((-1:ℝ) + trace m j)) = 1 := by
  have g := prod_perm o (fun j => -1-trace m j)
  have h : ∏ j ∈ places m, (-1-trace m j) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    rcases (sides hm o hj).2 with a|a <;> linarith [a.1]
  apply mul_right_cancel₀ h
  rw [one_mul,← prod_mul_distrib]
  refine Eq.trans ?_ g.symm
  apply prod_congr rfl
  intro i hi
  rw [doub hm hi];ring

variable {s : Idx k ≃ ↥(places m)} {T : Z (Idx k)}

theorem prod_places {R : Type} [CommMonoid R] (s : Idx k ≃ ↥(places m)) (f : ℕ → R) :
    ∏ i, f (s i) = ∏ j ∈ places m, f j := by
  rw [s.prod_comp (fun j => f j.val)]
  exact Finset.prod_attach (places m) f

theorem sum_places {R : Type} [AddCommMonoid R] (s : Idx k ≃ ↥(places m)) (f : ℕ → R) :
    ∑ i, f (s i) = ∑ j ∈ places m, f j := by
  rw [s.sum_comp (fun j => f j.val)]
  exact Finset.sum_attach (places m) f

theorem norm (h : Model (θ s) T) (b v : ℤ) :
    ((A T b v).det:ℝ) = ∏ j ∈ places m, ((b:ℝ)+v*trace m j) := by
  rw [detEigen h (action h b v)]
  exact prod_places s (fun j => (b:ℝ)+v*trace m j)

theorem abs_det (h : Model (θ s) T) (b v : ℤ) :
    (H T b v).det.natAbs = (A T b v).det.natAbs := by
  rw [H,Matrix.det_mul,mul_comm]
  exact AdjSymbol.abs_unit (unitW h) _

theorem left_abs (hm : 3<m) (o : Odd m) (h : Model (θ s) T) :
    (H T (-1) 1).det.natAbs = 1 := by
  have e : (A T (-1) 1).det = 1 := by
    apply Int.cast_injective (α:=ℝ)
    rw [norm h];simpa using left_unit hm o
  rw [abs_det h,e];rfl

theorem right_abs (hm : 3<m) (h : Model (θ s) T) (d : ¬ 3 ∣ m) :
    (H T (-1) (-1)).det.natAbs = 1 := by
  have c : (3:ℤ).natAbs.Coprime m := Nat.prime_three.coprime_iff_not_dvd.mpr d
  have z := UnitPoly.unit hm h (x:=1) (by rw [Int.natCast_dvd];simp;omega)
    (by decide : Odd (3:ℤ)) c
  have e : (A T (-1) (-1)).det =
      (-1:ℤ)^(k+1) * (Polynomial.aeval T (value (Polynomial.X:Polynomial ℤ) 1 3)).det := by
    apply Int.cast_injective (α:=ℝ)
    rw [Int.cast_mul,Int.cast_pow,det_value h,detEigen h (action h (-1) (-1))]
    rw [← show ∏ _ : Idx k, ((-1:ℤ):ℝ) = ((-1:ℤ):ℝ)^(k+1) by simp [Idx],← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp [value,FirstPrimes.Lucas.V,show (3:ℤ).sign = 1 by decide]
    ring
  rw [abs_det h,e,Int.natAbs_mul,Int.natAbs_pow]
  rcases Int.isUnit_iff.mp z with f|f <;> rw [f] <;> simp

def slope (both : Bool) : ℤ := if both then -1 else 1

theorem jacobi (hm : 3<m) (o : Odd m) (h : Model (θ s) T) (both : Bool)
    (q : IsCoprime (Polynomial.aeval (slope both) (poly m both x u))
      (H T (-1) (slope both)).det) :
    jacobiSym (Polynomial.aeval (slope both) (poly m both x u))
      (H T (-1) (slope both)).det.natAbs = 1 := by
  cases both
  · rw [show slope false=1 by rfl,left_abs hm o h,jacobiSym.one_right]
  · rw [show slope true= -1 by rfl] at q ⊢
    by_cases d : 3 ∣ m
    · rw [ref_square o d] at q ⊢
      rw [sq] at q
      exact jacobiSym.sq_one' (by
        simpa only [Int.gcd,Int.natAbs_natCast] using Int.isCoprime_iff_gcd_eq_one.mp q.of_mul_left_left)
    · rw [right_abs hm h d,jacobiSym.one_right]

end FirstPrimes.RefNorm
