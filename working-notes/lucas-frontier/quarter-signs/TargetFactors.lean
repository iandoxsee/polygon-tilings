import CloseTransport
import OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
namespace Granville.FieldData
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open LucasTail.Probe

open OAI.NumberTheory.ABC.Effective.Fold
open OAI.NumberTheory.ABC.Effective
variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m k : ℕ}
variable (a : FieldData P Q m K) {p : Setup}

/-- Only factors at the target, before all digit, label and transport choices. -/
structure LocalFactors (p : Setup) (k : ℕ) where
  D : ℕ
  hd : 0 < D
  U : ℝ
  small : (D:ℝ) ≤ exp U
  cost : U ≤ p.H / (sep p.toParams)^67
  B : Fin 3 → Fin p.par.E → ℝ
  pos : ∀ i x, 0 ≤ B i x
  bound : ∀ i x, B i x ≤ p.H+1
  total : ∀ i, ∑ x, (powIdx x:ℝ) * B i x ≤ p.H + 1
  f : Fin 3 → Fin p.par.E → 𝓞 K
  identity (j) : ((↑(∏ x, f j x ^ powIdx x)):K) = D * a.twisted k j
  fits (j x) (v : InfinitePlace K) : v (f j x:K) ≤ exp (B j x + U)
  x : Fin p.par.E
  top : 300 ≤ powIdx x
  high (v : InfinitePlace K) (j : Fin 3) :
    v (f j x:K) ≤ exp (B j x + U -
      (p.H + 1 - log (v (a.twisted k j))) / powIdx x)
  mass (v : FinPlace K) : ∃ (j : Fin 3) (w : Fin p.par.E → ℝ),
    (∀ y, 0 ≤ w y) ∧
    (∑ y, (powIdx y : ℝ) * w y) = -logs (a.twisted k) (.fin v) ∧
    (∑ y, w y) ≤ localRad (a.twisted k) (.fin v) + (∑ y, (powIdx y : ℝ) * w y) / 300 ∧
    ∀ y, v.abv (f j y:K) ≤ exp (-w y)


set_option maxHeartbeats 3000000 in
theorem weights
    (hr : room p.k (Module.finrank ℚ K) (ht a.g) p.H)
    (b : a.LocalFactors p k) : ∃ t : a.WeightData p k, a.Cheap t := by
  let q := p.toParams
  let d : ℝ := Module.finrank ℚ K
  let Z := 1.0001 * q.H / q.k
  let T := 1.0002 * q.H / q.k
  let Y := q.H / (sep q)^60
  let h : p.Label → ℝ := labelCost (q.T*q.H) (q.T*q.H / sep q)
  let W : p.Label → ℝ := labelCost T Y
  have c : sep q ≤ q.X := by scl unfold [sep] only [q.bounds]
  have lb : exp ((q.k:ℝ)^20) ≤ sep q := le_rfl
  have cost : b.U ≤ q.H / (sep q)^67 := b.cost
  have e : (p.par.E:ℝ) ≤ q.s := by exact_mod_cast p.par.E_le
  have hd : 1 ≤ d := by unfold d; exact_mod_cast Module.finrank_pos
  have hg : 0 ≤ ht a.g := by linarith only [a.hsmall]
  have ht0 : 0 ≤ 1 + ht a.g + log d := by linarith only [hg, log_nonneg hd]
  have joint := (a.fields hr).2
  have o : 1 + ht a.g + log d ≤ q.H / (sep q)^70 := by
    refine le_trans ?_ joint
    have pn : 1 ≤ (need K p:ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
    have pw : 1 ≤ (p.s:ℝ)^9 * (2*d)^8 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ p.one_le_s) (one_le_pow₀ (by linarith only [hd]))
    exact (le_mul_of_one_le_left ht0 pw).trans (le_mul_of_one_le_left
      (mul_nonneg (zero_le_one.trans pw) ht0) pn)
  have tight : ((q.k:ℝ)+3*(p.par.E:ℝ)^2 + 2) * (T+3) ≤ 1.001*q.H := by
    scl unfold [T] only [q.bounds,e]
  have base : Z ≤ T := by scl unfold [Z,T] only [q.bounds]
  have hz : 1 ≤ Z := by scl unfold [Z] only [q.bounds]
  have gap : p.σ.separation ≤ sep q := by
    change q.σ.separation ≤ _
    scl unfold [Scale.separation,Scale.mstar,Scale.B,Scale.zeta] only [q.bounds,lb]
  have n : 0 ≤ sep q := (exp_pos _).le
  refine ⟨⟨b.D,b.hd,b.U,b.small,Z,hz,?_,?_,b.B,b.pos,b.bound,b.total,b.f,b.identity,b.fits,
    h,rfl,?_,?_,W,?_,?_,base,?_,?_,tight,b.x,b.top,b.high,b.mass⟩,?_,?_⟩
  · change q.H + 1 ≤ ((q.k:ℝ)-2)*Z
    rw [sub_mul,le_sub_iff_add_le]
    scl unfold [Z] only [q.bounds]
  · exact cost.trans (by scl unfold [Z] only [q.bounds,c,lb])
  · rintro (_|l)
    · exact le_rfl
    · change (q.T:ℝ)*q.X^995 ≤ q.T*q.H/sep q
      scl only [q.bounds,c,lb]
  · intro l
    change p.σ.separation * (q.T*q.H/sep q) ≤ q.T*q.H
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (exp_pos _)).mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left gap (mul_nonneg (Nat.cast_nonneg _) q.H_pos.le))
  · rintro (_|l)
    · exact zero_le_one.trans (hz.trans base)
    · exact div_nonneg q.H_pos.le (pow_nonneg n _)
  · change 2*exp Z*(1+2*(d*exp (ht a.g))) ≤ exp T
    have u : 1 ≤ d * exp (ht a.g) :=
      one_le_mul_of_one_le_of_one_le hd (one_le_exp_iff.mpr hg)
    have left : 2*exp Z*(1+2*(d*exp (ht a.g))) ≤ 6*exp Z*(d*exp (ht a.g)) := by
      linarith only [mul_le_mul_of_nonneg_left u (exp_pos Z).le]
    apply left.trans
    have six : (6:ℝ) ≤ exp 6 := by linarith only [add_one_le_exp 6]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right six
      (exp_pos _).le) (zero_le_one.trans u))
    have cmp : 6 + Z + (log d + ht a.g) ≤ T := by
      have t : 6 + Z + q.H / (sep q)^70 ≤ T := by
        scl unfold [Z,T] only [q.bounds,c,lb]
      linarith only [o,t]
    simpa only [exp_add,exp_log (by linarith only [hd] : 0 < d)] using exp_le_exp.mpr cmp
  · intro l
    have al : a.allowance p b.U + 3 ≤ q.H / (sep q)^65 := by
      have m : q.H / (sep q)^67 + q.s * (100 * log q.H) + q.H / (sep q)^70 + 3 ≤
          q.H / (sep q)^65 := by scl only [q.bounds,c,lb]
      change b.U + q.s * (100 * log q.H) + (log d + ht a.g) + 3 ≤ _
      linarith only [o,cost,m]
    exact (mul_le_mul_of_nonneg_left al (by positivity : 0 ≤ (q.k:ℝ)^3)).trans
      (show _ ≤ Y by scl unfold [Y] only [q.bounds,c,lb])
  · rintro (_|l)
    · change (q.T:ℝ)*_ ≤ 3*(q.T*q.H)
      exact (mul_le_mul_of_nonneg_left tight (Nat.cast_nonneg q.T)).trans
        (by have := q.H_pos; nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) q.T) this.le])
    · change (q.T:ℝ)*(((q.k:ℝ)+3*(p.par.E:ℝ)^2+2)*(Y+3)) ≤ 3*(q.T*q.H/sep q)
      scl unfold [Y] only [q.bounds,c,lb,e]
  · exact fun _ => le_rfl
  · exact fun _ => le_rfl

#print axioms weights
end Granville.FieldData
namespace Granville
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded

/-- Only the scaled target factorization with local bounds remains. -/
def TargetConstruction : Prop :=
  ∀ (P Q : ℤ), Admissible P Q → ∀ m k : ℕ, 0 < m → 0 < k →
    ∀ (F : Type) [Field F] [NumberField F] (a : FieldData P Q m F),
    ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:F) a.z m)) →
    ∀ p : Setup, p.H = k * ht a.g → p.s = 2^5800 →
      p.k = digits (2^5800) → p.eps = 1/100 →
      room p.k (Module.finrank ℚ F) (ht a.g) p.H →
      Nonempty (a.LocalFactors p k)

theorem prices_of_target (build : TargetConstruction) : FactorPrices := by
  intro P Q hp m k hm hk F instF nf a span p he hs hb heps room
  obtain ⟨f⟩ := build P Q hp m k hm hk F a span p he hs hb heps room
  obtain ⟨b,cheap⟩ := a.weights room f
  exact ⟨b,a.pricesOfCheap room b cheap⟩

theorem uniform_of_target (build : TargetConstruction) (P Q : ℤ) (hp : Admissible P Q)
    (n : ℕ) (hn : horizon (digits (2^5800)) ≤ n) : NewPrime P Q n :=
  uniform_of_prices (prices_of_target build) P Q hp n hn

#print axioms prices_of_target
#print axioms uniform_of_target
end Granville
