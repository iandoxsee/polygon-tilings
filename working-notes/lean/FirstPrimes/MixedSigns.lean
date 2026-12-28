import FirstPrimes.GlobalQR

/-! The comparison for arbitrary signs. A place contributes precisely
when the two linear forms disagree in sign and the unit is negative. -/
noncomputable section
namespace FirstPrimes.MixedSigns
open Matrix Polynomial FirstPrimes.Border FirstPrimes.Inertia FirstPrimes.IntegralQR
open FirstPrimes.PhaseLaw FirstPrimes.Shear FirstPrimes.AdjSymbol FirstPrimes.PowerBasis
open FirstPrimes.TraceUnits FirstPrimes.GlobalQR
variable {ι : Type} [Fintype ι] {k : ℕ} {θ : Idx k → ℝ} {T : Z (Idx k)}

theorem point (w a b f : ℝ) (hw : w≠0) (ha : a≠0) (hb : b≠0) (hf : f≠0) :
    4 ∣ neg (w*a*f) - neg (w*a) - (neg (w*b*f) - neg (w*b)) - 2*((neg a+neg b)*neg f) := by
  rcases lt_or_gt_of_ne ha with g|g <;> rcases lt_or_gt_of_ne hw with h|h <;>
    rcases lt_or_gt_of_ne hb with j|j <;> rcases lt_or_gt_of_ne hf with l|l <;>
    norm_num [PhaseLaw.neg,mul_neg_iff,mul_pos_iff,h,j,l,g,h.not_gt,j.not_gt,l.not_gt,g.not_gt]

theorem compare_waves (w a b f : ι → ℝ) (hw : ∀ i, w i ≠ 0) (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (hf : ∀ i, f i ≠ 0) :
    wave ((count (fun i => w i*a i*f i):ℤ) - count (fun i => w i*a i)) *
    wave ((count (fun i => w i*b i*f i):ℤ) - count (fun i => w i*b i)) =
    sign (∑ i, (↑(neg (a i))+↑(neg (b i)):ZMod 2) * ↑(neg (f i))) := by
  simp only [← Int.cast_add,← Int.cast_mul,← Int.cast_sum]
  apply wave_diff
  rw [Int.emod_eq_zero_of_dvd]
  simp only [cast_count,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => point _ _ _ _ (hw i) (ha i) (hb i) (hf i)

theorem compare (h : Model θ T) (b v c u t t' : ℤ) (p : ℤ[X])
    (pos : ∀ i, value θ b v i ≠ 0) (cn : ∀ i, value θ c u i ≠ 0)
    (hb : b ≡ c [ZMOD 4]) (hv : v ≡ u [ZMOD 4])
    (o : Odd (H T b v).det) (cv : IsCoprime v (H T b v).det)
    (cu : IsCoprime u (H T c u).det)
    (e : b+v*t ≡ 0 [ZMOD (H T b v).det]) (j : c+u*t' ≡ 0 [ZMOD (H T c u).det])
    (fu : IsUnit (aeval T p).det) :
    jacobiSym (aeval t p) (H T b v).det.natAbs * jacobiSym (aeval t' p) (H T c u).det.natAbs =
      sign (∑ i, (↑(neg (value θ b v i))+↑(neg (value θ c u i)):ZMod 2) * ↑(neg (aeval (θ i) p))) ∧
      IsCoprime (aeval t' p) (H T c u).det := by
  have s := residue T hb hv
  have o' := sameOdd s o
  obtain ⟨lc,lc',_,l⟩ := localLaw h rfl cv e p fu
  obtain ⟨mc,mc',cy,m⟩ := localLaw h rfl cu j p fu
  have a := shape (form h b v)
  have b' := shape (form h c u)
  have d := shape (twisted h b v p)
  have f := shape (twisted h c u p)
  refine ⟨?_,cy⟩
  have r := ratio fu s ⟨a.1,o,lc⟩ ⟨b'.1,o',mc⟩
    ⟨d.1,by rw [det_mul];exact odd_mul o fu,lc'⟩
    ⟨f.1,by rw [det_mul];exact odd_mul o' fu,mc'⟩ a.2 b'.2 d.2 f.2 l m
  rw [r]
  apply compare_waves _ _ _ _ (nonzero h) pos cn
  intro i hi
  have g := detEigen h (eval_left T _ _ h.root p)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi] at g
  exact fu.ne_zero (Int.cast_eq_zero.mp g)

end FirstPrimes.MixedSigns
