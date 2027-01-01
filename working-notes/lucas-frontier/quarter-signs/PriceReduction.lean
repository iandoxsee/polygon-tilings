import AxisLucas
import FactorLengths
import IntegralNetwork

noncomputable section
namespace Granville
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace FieldData
variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m k : ℕ}
    (a : FieldData P Q m K) {p : Setup}

def overhead (s : ℕ) : ℝ :=
  let n := Module.finrank ℚ K
  (s:ℝ)^9 * (2 * n)^8 * (1 + ht a.g + log n)

def deg (K : Type) [Field K] [NumberField K] (s : ℕ) := jetDeg K s + 1

lemma table (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    (p : Setup) :
    ∃ u : JetTable K p.s (deg K p.s) (a.overhead p.s),
      ∀ z : 𝓞 K, ∀ J : ℝ, (∀ v : InfinitePlace K, v (z:K) ≤ exp J) →
        ‖u.encode z‖ ≤ exp (J + a.overhead p.s) := by
  have hn : 1 ≤ (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have hf : 1 ≤ 1 + ht a.g + log (Module.finrank ℚ K) := by linarith [a.hsmall,log_nonneg hn]
  have hs : 10^6 ≤ (p.s:ℝ) := (by norm_num : (10:ℝ)^6 ≤ 10^10).trans p.s_lo
  obtain ⟨d,x,f,nd,bd,bx,deg,norm,jet⟩ := scaledJets K hs hf (discr_tight a hp hm span)
  let y : 𝓞 K := d
  let R := Localization.Away y
  let φ := algebraMap (𝓞 K) R
  let t : R := IsLocalization.Away.invSelf y * φ x
  have eq : φ y * t = φ x := by
    unfold t
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  have dc : φ y = (d:R) := map_intCast φ d
  have unit : IsUnit (d:R) := dc ▸ (IsLocalization.Away.algebraMap_isUnit (S := R) y)
  refine ⟨⟨f,x,y,Int.cast_ne_zero.mpr nd,t,eq,deg,?_,jet R φ unit t (dc ▸ eq)⟩,norm⟩
  intro v
  refine ⟨bx v, ?_⟩
  simpa [y, overhead, InfinitePlace.map_intCast, Int.norm_eq_abs] using bd


def need (K : Type) [Field K] [NumberField K] (p : Setup) := deg K p.s

def signLog (p : Setup) (W : ℝ) := log (Fintype.card p.par.Axis) + W

/-- Only scalar bounds and grid choices. No masks, coefficients, matrices,
    prime distribution or transport data are part of this predicate. -/
def Prices (b : a.WeightData p k) : Prop :=
  ∃ (g : Grid p.toParams) (T U : ℝ), 0 ≤ T ∧ 0 ≤ U ∧
    signLog p (b.W none) + a.overhead p.s ≤ T ∧
    (∀ l, signLog p (b.W (some l)) + a.overhead p.s ≤ U) ∧
    T + 7 * (need K p : ℝ)^2 * p.k^2 ≤ g.r.far/2 ∧
    2 * (p.s : ℝ) + p.s * g.r.pad + p.X ^ 2 +
      (U + 7 * (need K p : ℝ)^2 * p.k^2) ≤ g.V ∧
    ∀ w : Wire p.toParams (need K p) p.k (copies p.toParams),
      w.σ = 1 / (p.k:ℝ) → w.δ = 1 / (p.k:ℝ) → w.H = a.overhead p.s → g.Budget w b.h

theorem routes (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    (b : a.WeightData p k) (pr : a.Prices b) : RoutesAt K p b.h b.W := by
  obtain ⟨g,T,U,ht,hu,lt,lu,far,budget,ready⟩ := pr
  have hn : 1 ≤ (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have ho : 0 ≤ a.overhead p.s := by
    have ha : 0 ≤ 1 + Granville.ht a.g + log (Module.finrank ℚ K) := by linarith only [a.hsmall,log_nonneg hn]
    unfold overhead
    exact mul_nonneg (by positivity) ha
  have ds : p.s ≤ need K p := by unfold need deg jetDeg; omega
  obtain ⟨w,ws,wd,wh,npos⟩ := wireAt p.toParams ds ho
  obtain ⟨u,nu⟩ := a.table hp hm span p
  intro z cong house A sign P str
  obtain ⟨r,rf,rl,rv,⟨approach⟩⟩ := g.realize w npos (ready w ws wd wh) str
  obtain ⟨shiftCong,bound⟩ := shiftBounds p.toParams A sign z cong b.W house
  have eq : 0 < (Fintype.card p.par.Axis : ℝ) := by positivity
  have size (i j) : ‖u.encode (shift p.toParams A z i j)‖ ≤
      exp (signLog p (b.W i) + a.overhead p.s) := by
    refine nu _ _ (fun v => ?_)
    rw [signLog,exp_add,exp_log eq]
    exact bound i j v
  have table' : ∃ u' : JetTable K p.s (need K p) w.H, u'.encode = u.encode := by
    rw [wh]; exact ⟨u,rfl⟩
  obtain ⟨u',he⟩ := table'
  apply makeRoute r w approach str u' _ shiftCong (Wt := T) (Wh := U)
  · rw [he]; exact fun j => (size none j).trans (exp_le_exp.mpr lt)
  · rw [he]; exact fun l j => (size (some l) j).trans (exp_le_exp.mpr (lu l))
  · exact ht
  · exact hu
  · rw [rf]; exact far
  · rw [rl,rv]; exact budget
end FieldData

/-- The effective tail from target factors and scalar estimates alone. -/
def FactorPrices : Prop :=
  ∀ (P Q : ℤ), Admissible P Q → ∀ m k : ℕ, 0 < m → 0 < k →
    ∀ (F : Type) [Field F] [NumberField F] (a : FieldData P Q m F),
    ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:F) a.z m)) →
    ∀ p : Setup, p.H = k * ht a.g → p.s = 2^5800 →
      p.k = digits (2^5800) → p.eps = 1/100 →
      room p.k (Module.finrank ℚ F) (ht a.g) p.H →
      ∃ b : a.WeightData p k, a.Prices b

theorem atScale_of_prices (build : FactorPrices) : AtScale := by
  intro P Q hp m k hm hk F instF nf a span p he hs hb heps room
  obtain ⟨b,pr⟩ := build P Q hp m k hm hk F a span p he hs hb heps room
  exact a.of_weights hp hm span hk b (a.routes hp hm span b pr)

theorem uniform_of_prices (build : FactorPrices) (P Q : ℤ) (hp : Admissible P Q)
    (n : ℕ) (hn : horizon (digits (2^5800)) ≤ n) : NewPrime P Q n :=
  uniform_of_atScale (atScale_of_prices build) P Q hp n hn

#print axioms FieldData.routes
#print axioms atScale_of_prices
#print axioms uniform_of_prices
end Granville
