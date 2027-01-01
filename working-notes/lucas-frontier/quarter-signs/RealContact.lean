import Granville
import ContactBudget
import FieldBounds

/-! A real-valued bridge. All number-field information still required is
listed in Model. The weights are never rounded. -/
open OAI.NumberTheory.Vojta.Unbounded NumberField Real
open IndexSplit LucasContact
noncomputable section
namespace Granville

variable {F : Type} [Field F] [NumberField F]
variable {n k m : ℕ} {P Q : ℤ} {L : List ℕ}

def localMass (y : F) (v : FinitePlace F) : ℝ :=
  log⁺ (v y⁻¹) / Module.finrank ℚ F

lemma selected (y : F) (S : Finset (FinitePlace F)) :
    ∑ v ∈ S, localMass y v ≤ ht y := by
  classical
  by_cases hy : y = 0
  · simp [hy, localMass, ht]
  let s := (FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)).toFinset
  have hs : Function.support (fun v : FinitePlace F => log⁺ (v y⁻¹)) ⊆
      (↑(S ∪ s) : Set (FinitePlace F)) := by
    intro v hv
    apply Finset.mem_union_right
    apply (FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)).mem_toFinset.mpr
    change v y⁻¹ ≠ 1
    intro h
    exact hv (by simp [h])
  unfold ht localMass
  rw [← Finset.sum_div, ← Height.logHeight₁_inv, NumberField.logHeight₁_eq,
    finsum_eq_sum_of_support_subset _ hs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_add_of_nonneg_of_le (Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) posLog_nonneg))
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => posLog_nonneg))

lemma sub_twist (g ζ : F) (hm : 0 < m) (hz : ζ^m = 1) (k : ℕ)
    (S : Finset (FinitePlace F)) :
    ∑ v ∈ S, localMass (1-g^k/ζ) v ≤ k * ht g + log 2 :=
  (selected _ S).trans ((ht_sub _).trans (by rw [ht_twist g ζ hm hz]))

lemma charge_point (split : Split n 2 m k L) (x : Row P Q k m)
    (bad : ¬ SimpleWitness P Q n) :
    2 * x.weight ≤ x.mult * x.weight + (L.map (fun p => x.charge p)).sum := by
  have h := cover split bad x
  by_cases h1 : x.mult = 1
  · simp [Row.simple,h1] at h
    rw [h1]; omega
  have e := x.pos
  have := Nat.mul_le_mul_right x.weight (show 2 ≤ x.mult by omega)
  omega

#print axioms selected

/-- The remaining geometric construction. At a good contact r is the
valuation of 1-g^k/ζ. Each row has unit counting weight and w is log Norm/f.
Only the two pointwise comparisons and the discarded support are needed. -/
structure Model (P Q : ℤ) (n m k : ℕ) (L : List ℕ) (F : Type) [Field F] [NumberField F] where
  g : F
  ζ : F
  root : ζ^m = 1
  nonzero : g^k/ζ ≠ 0
  nonone : g^k/ζ ≠ 1
  hsmall : 1/3 ≤ ht g
  htwo : log 2 ≤ 2 * ht g
  degree : Module.finrank ℚ F ≤ 2*m
  disc : OAI.NumberTheory.Vojta.normalizedLogDiscriminant F / 2 ≤ log (2*m : ℝ) + ht g
  S : Finset (FinitePlace F)
  x : FinitePlace F → Row P Q k m
  w : FinitePlace F → ℝ
  pos : ∀ v ∈ S, 0 ≤ w v
  unit : ∀ v ∈ S, (x v).weight = 1
  support : rad (g^k/ζ) ≤ (∑ v ∈ S, w v) + (log (8*n : ℝ) + 4*ht g)
  mult : ∀ v ∈ S, ((x v).mult : ℝ)*w v ≤ localMass (1-g^k/ζ) v
  hit : ∀ p ∈ L, ∀ s t : ℕ, p*s = 1+m*t → s ≤ m → ∀ v ∈ S,
    ((Row.rootWeight p s (x v) : ℕ) : ℝ) * w v ≤ localMass (1-g^(k/p)/ζ^s) v

variable (a : Model P Q n m k L F)

lemma old_one (split : Split n 2 m k L) (p : ℕ) (hp : p ∈ L) :
    ∑ v ∈ a.S, ((a.x v).charge p : ℝ)*a.w v ≤ ((k/p : ℕ) : ℝ)*ht a.g + log 2 := by
  obtain ⟨pr,pk,free⟩ := (split.mem p).mp hp
  obtain ⟨s,t,st,sm⟩ := invPrime split.posM pr free
  have hz : (a.ζ^s)^m = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, a.root, one_pow]
  refine le_trans (Finset.sum_le_sum ?_) (sub_twist a.g (a.ζ^s) split.posM hz (k/p) a.S)
  intro v hv
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((a.x v).major pk st))
    (a.pos v hv)) (a.hit p hp s t st sm v hv)

lemma old_list (split : Split n 2 m k L) (ps : List ℕ) (sub : ps ⊆ L) :
    ∑ v ∈ a.S, (((ps.map (fun p => (a.x v).charge p)).sum : ℕ) : ℝ)*a.w v ≤
      ((ps.map (fun p => k/p)).sum : ℕ) * ht a.g + ps.length * log 2 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h := old_one a split p (sub (by simp))
    have h' := ih (fun _ hx => sub (List.mem_cons_of_mem p hx))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      List.length_cons, Nat.cast_one]
    linarith

lemma no_witness (split : Split n 2 m k L) (bad : ¬ SimpleWitness P Q n) :
    2 * (∑ v ∈ a.S, a.w v) ≤ (k:ℝ)*ht a.g + log 2 +
      (k * ht a.g / 2 + L.length * log 2) := by
  have pt (v) (hv : v ∈ a.S) : 2 * a.w v ≤ localMass (1-a.g^k/a.ζ) v +
      (((L.map (fun p => (a.x v).charge p)).sum : ℕ) : ℝ)*a.w v := by
    have h := charge_point split (a.x v) bad
    rw [a.unit v hv, mul_one, mul_one] at h
    have e := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) (a.pos v hv)
    rw [Nat.cast_ofNat, Nat.cast_add, add_mul] at e
    exact e.trans (add_le_add_left (a.mult v hv) _)
  have h := Finset.sum_le_sum pt
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  apply h.trans
  apply add_le_add (sub_twist a.g a.ζ split.posM a.root k a.S)
  apply (old_list a split L (fun _ hx => hx)).trans
  have hh : 0 ≤ ht a.g := le_trans (by norm_num) a.hsmall
  have b : 2 * (((L.map (fun p => k/p)).sum : ℕ) : ℝ) ≤ k := by exact_mod_cast split.mass
  linarith [mul_le_mul_of_nonneg_right b hh]

#print axioms no_witness

include a in
lemma finish (split : Split n 2 m k L) {C : ℝ} (hC : 0 ≤ C)
    (abc : ∀ (E : Type) [Field E] [NumberField E] (y : E), y ≠ 0 → y ≠ 1 →
      ht y ≤ (1+1/8)*rad y + C / 2 * cost (1/8) E)
    (large : 4*(360*(⌈C⌉₊+1))^6 < n) : SimpleWitness P Q n := by
  by_contra bad
  have gap : (360*((⌈C⌉₊ : ℝ)+1))^2 < (k:ℝ) := by
    have h : (360*(⌈C⌉₊+1))^2 < k := by
      apply split.k_positive_gap
      rw [← Nat.pow_mul]
      exact large
    exact_mod_cast h
  have hk : (0:ℝ) < k := by exact_mod_cast split.posK
  have gap' : 360*(C+1) < √(k:ℝ) := by
    have : 360*((⌈C⌉₊ : ℝ)+1) < √(k:ℝ) := Real.lt_sqrt_of_sq_lt gap
    linarith [Nat.le_ceil C]
  have he : 1 ≤ √(k:ℝ) := by linarith
  have eh : 0 < ht a.g := by linarith [a.hsmall]
  have size : (L.length:ℝ) ≤ 2*√(k:ℝ) := by
    have he' : L.length * L.length ≤ 2*k :=
      le_trans (squareLength _) (Nat.mul_le_mul_left 2 split.count)
    have hh : (L.length:ℝ)*L.length ≤ 2*k := by exact_mod_cast he'
    nlinarith [Real.sq_sqrt hk.le, Real.sqrt_nonneg (k:ℝ)]
  have hb := bound_logs split a.hsmall a.disc
    (show (Module.finrank ℚ F:ℝ) ≤ 2*m by exact_mod_cast a.degree) (by positivity)
  have cost' : C / 2 * cost (1/8) F ≤ C * (50*√k*ht a.g) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb.1 hC)
    unfold cost
    linarith [show 0 ≤ C * (Module.finrank ℚ F:ℝ)^(1/8:ℝ) by positivity]
  have support := a.support.trans (add_le_add_right hb.2 _)
  have h := abc F _ a.nonzero a.nonone
  rw [ht_twist _ _ split.posM a.root] at h
  have loss : L.length * log 2 ≤ 4*√k*ht a.g := by
    have t := mul_le_mul size a.htwo (log_nonneg (by norm_num)) (by positivity)
    linarith
  have l2 : log 2 ≤ 2*√k*ht a.g := by nlinarith [a.htwo]
  have gt := mul_lt_mul_of_pos_right gap' (show 0 < √(k:ℝ)*ht a.g by positivity)
  have good : 360*(C+1)*(√k*ht a.g) < k*ht a.g := by
    rwa [← mul_assoc (√(k:ℝ)) (√(k:ℝ)), Real.mul_self_sqrt hk.le] at gt
  linarith only [h, good, support, cost', no_witness a split bad, loss, l2,
    show 0 ≤ √(k:ℝ)*ht a.g by positivity,
    show 0 ≤ C*√k*ht a.g by positivity]

/-- Nonvanishing of the positive Lucas terms expresses nontorsion
once the repeated-root case is excluded. -/
def Admissible (P Q : ℤ) : Prop :=
  P ≠ 0 ∧ Q ≠ 0 ∧ IsCoprime P Q ∧ P^2-4*Q ≠ 0 ∧
    ∀ j : ℕ, 0 < j → LayerPrimitive.U P Q j ≠ 0

def Construction : Prop :=
  ∀ (P Q : ℤ), Admissible P Q → ∀ (n m k : ℕ) (L : List ℕ), Split n 2 m k L →
    ∃ (F : Type) (_inst : Field F) (_nf : NumberField F), Nonempty (Model P Q n m k L F)

theorem simple_eventually (abc : SharpHigherAbc) (build : Construction) :
    ∃ N : ℕ, ∀ P Q, Admissible P Q → ∀ n : ℕ, N ≤ n → SimpleWitness P Q n := by
  obtain ⟨C,hC,H⟩ := uniform abc (show (0:ℝ) < 1/8 by norm_num) (show (0:ℝ) < 1/8 by norm_num)
  refine ⟨4*(360*(⌈2*C⌉₊+1))^6+1,?_⟩
  intro P Q hp n hn
  obtain ⟨m,k,L,s⟩ := splitIndex (n := n) (t := 2) (by omega) (by decide)
  obtain ⟨F,inst,nf,⟨a⟩⟩ := build P Q hp n m k L s
  apply finish a s (C := 2*C) (by positivity) _ hn
  simpa only [mul_div_cancel_left₀ C (by norm_num : (2:ℝ) ≠ 0)] using H

theorem granville (abc : SharpHigherAbc) (build : Construction) :
    ∃ N : ℕ, ∀ P Q, Admissible P Q → ∀ n : ℕ, N ≤ n → LayerPrimitive.HasWitness P Q n := by
  obtain ⟨N,H⟩ := simple_eventually abc build
  exact ⟨N,fun P Q hp n hn => (H P Q hp n hn).hasWitness⟩

#print axioms simple_eventually
#print axioms granville
end Granville

