import LucasEncoding
import FoldedTurn

noncomputable section
namespace Granville.FieldData
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open LucasTail.Probe

variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m : ℕ}
variable (a : FieldData P Q m K)

/-- Arithmetic before the digit expansion. The factors are required just at
    the target. There are no assumptions about replacement coordinates. -/
structure Factors (p : Setup) (c : p.par.Code) (k : ℕ) where
  D : ℕ
  hd : 0 < D
  U : ℝ
  small : (D:ℝ) ≤ exp U
  R : ℕ
  hr : 2 ≤ R
  f : Fin 3 → Fin p.par.E → 𝓞 K
  identity (j) : ((↑(∏ x, f j x ^ powIdx x)):K) = D * a.twisted k j
  fits (j x) (v : InfinitePlace K) : v (f j x:K) ≤ (R:ℝ)^(len c j x)
  h : p.Label → ℝ
  target : h none = p.height none
  floor (i) : p.height i ≤ h i
  gap (l : p.primes) : p.σ.separation * h (some l) ≤ h none
  W : p.Label → ℝ
  nonneg (i) : 0 ≤ W i
  capacity : R*(1+2*((Module.finrank ℚ K:ℝ)*exp (ht a.g))) ≤ exp (W none)
  cheap (l : p.primes) : (p.k:ℝ)^3 * (a.allowance p U + 3) ≤ W (some l)
  budget (i) : (p.T : ℝ) * (((digitForm c).K + 2 : ℝ) * (W i+3)) ≤ 3*h i
  tight : ((digitForm c).K + 2 : ℝ) * (W none+3) ≤ 1.001 * p.H
  x : Fin p.par.E
  top : 300 ≤ powIdx x
  high (v : InfinitePlace K) (j : Fin 3) :
    v (f j x:K) ≤ exp (((digitForm c).n j x : ℝ) * W none -
      (p.H + 1 - log (v (a.twisted k j))) / powIdx x)
  mass (v : FinPlace K) : ∃ (j : Fin 3) (w : Fin p.par.E → ℝ),
    (∀ y, 0 ≤ w y) ∧
    (∑ y, (powIdx y : ℝ) * w y) = -logs (a.twisted k) (.fin v) ∧
    (∑ y, w y) ≤ localRad (a.twisted k) (.fin v) + (∑ y, (powIdx y : ℝ) * w y) / 300 ∧
    ∀ y, v.abv (f j y:K) ≤ exp (-w y)

/-- A route construction need only use congruence and the chosen coordinate
    bounds. In particular it can be independent of all factor valuations. -/
def RoutesAt (K : Type) [Field K] [NumberField K] (p : Setup) (h W : p.Label → ℝ) : Prop :=
  ∀ z : p.Label → p.par.Axis → 𝓞 K,
    (∀ l : p.primes, ∀ j, (l.val : 𝓞 K)^p.s ∣ z none j - z (some l) j) →
    (∀ i, ∀ v : InfinitePlace K, ∀ j, v (z i j:K) ≤ exp (W i)) →
    ∀ A : Fin p.σ.n → p.par.Axis → ℤ, (∀ j x, |A j x| = 1) →
    ∀ P : Families p.s p.s, P.Strong (singleJetIndex p.s).shape p.σ.a p.q →
      Nonempty (Route p.toParams h (shift p.toParams A z) P)

set_option maxHeartbeats 800000 in
theorem of_factors (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    {k : ℕ} (hk : 0 < k) {p : Setup} {c : p.par.Code} (b : a.Factors p c k)
    (routes : RoutesAt K p b.h b.W) :
    Nonempty (Inputs p c (a.twisted k) (localRad (a.twisted k))) := by
  obtain ⟨t,te,ts⟩ := a.encode hp hm span p c b.hr le_rfl b.f b.fits
  have eq (i) : (value t ((digitForm c).a i):K) = b.D * a.twisted k i := by
    have h : value t ((digitForm c).a i) = ∏ x, b.f i x ^ powIdx x := by
      simp only [Form.a,map_prod,map_pow, te]
    rw [h]
    exact b.identity i
  choose y rel nz con size using a.replacements hp hm span p c k t b.hd b.small eq
  let z : p.Label → p.par.Axis → 𝓞 K
    | none => t
    | some l => y l
  have house (i) (v : InfinitePlace K) (j) : v (z i j:K) ≤ exp (b.W i) := by
    cases i with
    | none => exact (ts v j).trans b.capacity
    | some l => exact (size l v j).trans (exp_le_exp.mpr (b.cheap l))
  refine ⟨⟨b.h,b.target,b.floor,b.gap,z,?_,?_,con,b.W,b.nonneg,house,b.budget,b.tight,
    b.x,b.top,?_,?_,(singleJetIndex p.s).shape,routes z con house⟩⟩
  · rintro (_|l)
    · change value t _ + value t _ = value t _
      apply Subtype.ext
      change ((↑(value t _ + value t _)):K) = (value t _:K)
      push_cast
      refine (congrArg₂ (· + ·) (eq 0) (eq 1)).trans ((Eq.trans ?_ (eq 2).symm))
      rw [← mul_add]
      exact congrArg ((b.D:K) * ·) (show a.twisted k 0 + a.twisted k 1 = a.twisted k 2 from
        (sub_eq_add_neg _ _).symm)
    · exact rel l
  · rintro (_|l) i
    · have h := (a.twisted_facts hp hm hk).1 i
      intro e
      have w := eq i
      change value t _ = 0 at e
      rw [e] at w
      push_cast at w
      exact (mul_ne_zero (Nat.cast_ne_zero.mpr b.hd.ne') h) w.symm
    · exact nz l i
  · intro v j
    change v ((value t ((digitForm c).g j b.x)):K) ≤ _
    rw [te]
    exact b.high v j
  · intro v
    obtain ⟨j,w,pos,wt,cost,bs⟩ := b.mass v
    refine ⟨j,w,pos,wt,cost, fun x => ?_⟩
    change v.abv ((value t ((digitForm c).g j x)):K) ≤ _
    rw [te]
    exact bs x

#print axioms of_factors
end Granville.FieldData
