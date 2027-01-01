import PriceBounds
import TransportBudget
import WideGrid
import OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
namespace Granville.FieldData
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational.Probes

variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m k : ℕ}
  (a : FieldData P Q m K) {p : Setup}


/-- Two scalar constraints on the auxiliary price and digit bounds. -/
def Cheap (b : a.WeightData p k) : Prop :=
  (∀ l, (p.T:ℝ) * p.H / sep p.toParams ≤ b.h (some l)) ∧
  (∀ l, b.W (some l) ≤ p.H / (sep p.toParams)^60)

set_option maxHeartbeats 1600000 in
theorem pricesOfCheap
    (hr : room p.k (Module.finrank ℚ K) (ht a.g) p.H)
    (b : a.WeightData p k) (cheap : a.Cheap b) : a.Prices b := by
  obtain ⟨d,joint⟩ := a.fields hr
  have dn : 1 ≤ (need K p:ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have hn : 1 ≤ (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have oh : 0 ≤ a.overhead p.s := by
    unfold overhead
    exact mul_nonneg (by positivity) (by linarith [a.hsmall, log_nonneg hn])
  have over := (le_mul_of_one_le_left oh dn).trans joint
  let q := p.toParams
  obtain ⟨g,gl,v,rc,re,gm,gn⟩ := wideGrid q
  have c : sep q ≤ q.X := by scl unfold [sep] only [q.bounds]
  have lb : exp ((q.k:ℝ)^20) ≤ sep q := le_rfl
  have ax : log (Fintype.card p.par.Axis) ≤ (q.k:ℝ)^2 :=
    (log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast axis_le p.par)
  have bound : b.W none ≤ 1.001 * q.H / q.k := by
    apply (le_div_iff₀ q.k_pos).mpr
    rw [mul_comm]
    refine le_trans ?_ b.tight
    exact mul_le_mul (by linarith only [sq_nonneg (p.par.E:ℝ)] :
      (p.k:ℝ) ≤ (p.k:ℝ) + 3*(p.par.E:ℝ)^2 + 2)
      (by linarith) (b.nonneg none) (by positivity)
  refine ⟨g,3*q.H/q.k,q.H/(sep q)^55,?_,?_,?_,?_,?_,?_,?_⟩
  · exact div_nonneg (mul_nonneg (by norm_num) q.H_pos.le) q.k_pos.le
  · exact div_nonneg q.H_pos.le (by unfold sep; positivity)
  · refine (add_le_add (add_le_add ax bound) over).trans ?_
    change (q.k:ℝ)^2 + 1.001 * q.H / q.k + q.H/(sep q)^70 ≤ _
    scl only [q.bounds,c,lb]
  · intro l
    refine (add_le_add (add_le_add ax (cheap.2 l)) over).trans ?_
    change (q.k:ℝ)^2 + q.H/(sep q)^60 + q.H/(sep q)^70 ≤ _
    scl only [q.bounds,c,lb]
  · change 3*q.H/q.k + 7*(need K p:ℝ)^2*q.k^2 ≤ _
    have dd : (need K p:ℝ) ≤ q.X^20 := d
    scl only [q.bounds,g.r.bounds,dd]
  · rw [v]
    change 2 * (q.s : ℝ) + q.s * g.r.pad + q.X ^ 2 +
      (q.H/(sep q)^55 + 7 * (need K p:ℝ)^2 * q.k^2) ≤ q.H/(sep q)^45
    have dd : (need K p:ℝ) ≤ q.X^20 := d
    scl only [q.bounds,g.r.bounds,c,lb,dd]
  · intro w ws wd wh
    apply budgets q d b.target cheap.1 g gl rc re gm gn w ws wd
    rw [wh]
    exact joint

theorem routesOfCheap (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    (hr : room p.k (Module.finrank ℚ K) (ht a.g) p.H)
    (b : a.WeightData p k) (cheap : a.Cheap b) : RoutesAt K p b.h b.W :=
  a.routes hp hm span b (a.pricesOfCheap hr b cheap)

#print axioms pricesOfCheap
#print axioms routesOfCheap
end Granville.FieldData
