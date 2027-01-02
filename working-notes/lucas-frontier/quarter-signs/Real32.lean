import HalfDepth29
import Mathlib.Analysis.MeanInequalities

noncomputable section
namespace Granville.Real32
open Polynomial Finset OldBound Rigidity29 Audit28 ExceptionAudit
open scoped ComplexConjugate
set_option maxHeartbeats 1100000
variable {P Q : ℤ} {n : ℕ}

lemma avg {ι : Type} (s : Finset ι) (c : ι → ℝ) {A D : ℝ}
    (ha : 0 < A) (hd : 0 ≤ D) (hc : ∀ i ∈ s, 0 ≤ c i)
    (h : 1 ≤ ∏ i ∈ s, c i) :
    (A+D)^s.card ≤ ∏ i ∈ s, (A+D*c i) := by
  have p : 0 < A+D := by positivity
  have low := Real.one_le_rpow h (show 0 ≤ D/(A+D) by positivity)
  have le := mul_le_mul_of_nonneg_left low (pow_nonneg p.le s.card)
  rw [mul_one,← Real.finsetProd_rpow s c hc,← prod_const,← prod_mul_distrib] at le
  rw [prod_const] at le
  refine le.trans (prod_le_prod₀ (fun i hi => mul_nonneg p.le
    (Real.rpow_nonneg (hc i hi) _)) ?_)
  intro i hi
  have f := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ A/(A+D) by positivity) (show 0 ≤ D/(A+D) by positivity)
    zero_le_one (hc i hi) (by rw [← add_div,div_self p.ne'])
  rw [Real.one_rpow, one_mul] at f
  apply (mul_le_mul_of_nonneg_left f p.le).trans
  exact le_of_eq (by field_simp)

lemma unitprod (hn : 2<n) (x : ℤ) (hx : x^2=1) :
    1 ≤ ∏ z ∈ primitiveRoots n ℂ, ‖(x:ℂ)-z‖^2 := by
  have pos : 0<n := by omega
  have eq : (∏ z ∈ primitiveRoots n ℂ, ((x:ℂ)-z)) =
      ((eval x (cyclotomic n ℤ):ℤ):ℂ) := by
    have h := eval₂_at_apply (p:=cyclotomic n ℤ) (Int.castRingHom ℂ) x
    rw [← eval_map, map_cyclotomic_int, cyclotomic_eq_prod_X_sub_primitiveRoots
      (Complex.isPrimitiveRoot_exp n pos.ne'), eval_prod] at h
    simpa using h
  have ne : eval x (cyclotomic n ℤ) ≠ 0 := by
    intro h
    have z := eq.trans (by rw [h, Int.cast_zero])
    obtain ⟨u,hu,e⟩ := prod_eq_zero_iff.mp z
    have dv := ((mem_primitiveRoots pos).mp hu).dvd_of_pow_eq_one 2 (by
      rw [← sub_eq_zero.mp e]; exact_mod_cast hx)
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  rw [prod_pow,← norm_prod,eq,Complex.norm_intCast,← Int.cast_abs,← Nat.cast_natAbs]
  exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ (eval x (cyclotomic n ℤ)).natAbs
      from Int.natAbs_pos.mpr ne))

lemma pairprod (hn : 0<n) (a b : ℂ) :
    (∏ z ∈ primitiveRoots n ℂ, ‖a-z*b‖*‖a-conj z*b‖) = ‖piece a b n‖^2 := by
  have h : ∀ z ∈ primitiveRoots n ℂ, conj z ∈ primitiveRoots n ℂ := by
    intro z hz
    have pr := (mem_primitiveRoots hn).mp hz
    rw [← Complex.inv_eq_conj (pr.norm'_eq_one hn.ne')]
    exact (mem_primitiveRoots hn).mpr pr.inv
  rw [prod_mul_distrib,piece,norm_prod,sq]
  congr 1
  exact prod_bij (fun z _ => conj z) h
    (fun _ _ _ _ e => by simpa using congrArg (starRingEnd ℂ) e)
    (fun z hz => ⟨conj z,h _ hz,by simp⟩) (fun z _ => rfl)

def scale (P Q : ℤ) : ℝ :=
  (if 0<Q then (P:ℝ)^2-4*Q else (P:ℝ)^2) + |(Q:ℝ)|

/-- A lower bound for the actual integral last layer, for every real-root pair. -/
theorem real_layer (hp : Admissible P Q) (hn : 30<n) (real : 4*Q<P^2) :
    scale P Q ^ n.totient ≤ (last P Q n : ℝ)^2 := by
  obtain ⟨a,b,_,hs,hq,_⟩ := RationalTriple.arch hp hn
  rw [exact_piece hp (by omega) a b hs hq,← pairprod (by omega)]
  let A := if 0<Q then (P:ℝ)^2-4*Q else (P:ℝ)^2
  let x : ℤ := if 0<Q then 1 else -1
  have ha : 0<A := by
    unfold A
    split
    · exact sub_pos.mpr (by exact_mod_cast real)
    exact sq_pos_of_ne_zero (by exact_mod_cast hp.1)
  let c := fun z : ℂ => ‖(x:ℂ)-z‖^2
  have hx : x^2=1 := by unfold x; split <;> norm_num
  have low := avg (primitiveRoots n ℂ) c ha (abs_nonneg (Q:ℝ))
    (fun z _ => sq_nonneg _) (unitprod (by omega) x hx)
  rw [Complex.card_primitiveRoots] at low
  refine low.trans (le_of_eq (prod_congr rfl ?_))
  intro z hz
  have hz1 := ((mem_primitiveRoots (by omega : 0<n)).mp hz).norm'_eq_one (by omega)
  rw [← trace_identity hs hq hz1]
  have h : 0 ≤ A + |(Q:ℝ)| * c z := add_nonneg ha.le
    (mul_nonneg (abs_nonneg _) (sq_nonneg _))
  suffices eq : A + |(Q:ℝ)| * c z = (P:ℝ)^2-traceRoot z * Q by
    rw [← eq,abs_of_nonneg h]
  unfold c A x traceRoot
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq z,hz1]
  split
  next pos =>
    rw [abs_of_pos (show 0<(Q:ℝ) by exact_mod_cast pos)]
    simp
    ring
  next neg =>
    rw [abs_of_nonpos (show (Q:ℝ)≤0 by exact_mod_cast (le_of_not_gt neg))]
    simp
    ring

#print axioms real_layer
end Granville.Real32
