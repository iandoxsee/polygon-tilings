module
public import NestedPads
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoefficientBounds
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoefficientBounds
public import OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
public import OAI.NumberTheory.ABC.Transport.BoxBoundary
public import OAI.NumberTheory.ABC.Transport.EvenFibers
public import OAI.NumberTheory.ABC.Transport.Match

/- Additive version of the palette bound and propagation of divisibility.
   Uses the intermediate bounds in openai/math a2bbc6fd, Central/CoefficientBounds
   (Apache-2.0). -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open Real MvPolynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Effective.Fold
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s r d m M D : ℕ} {W : ℝ} {f g : MvPolynomial (Fin r) ℤ}

theorem JetIndex.palette_additive (J : JetIndex s r d)
    (hs : s ≤ D) (deg : f.totalDegree ≤ D) (hW : 0 ≤ W) (size : ‖f‖ ≤ exp W)
    (c : Color r m M) (j : Node r m) :
    Tiny (r * (m : ℝ) + (M + (W + D * m)) + D * m)
      (J.motion (paint f c) (point ℤ j)) := by
  refine Tiny.of_entry (by positivity) fun root => ?_
  exact motion_size J (by positivity) hs ((degree_paint ..).trans deg)
    (paint_norm deg size c) j root

theorem JetIndex.palette_congr (J : JetIndex s r s)
    (c : Color r m M) (j : Node r m) (l : ℕ)
    (h : ∃ w : MvPolynomial (Fin r) ℤ, f - g = (l ^ s) • w) :
    reduceHom s l (J.motion (paint f c) (point ℤ j)) =
    reduceHom s l (J.motion (paint g c) (point ℤ j)) := by
  obtain ⟨w, hw⟩ := h
  have hp : paint f c - paint g c = (l ^ s) • paint w c := by
    rw [paint, paint, paint, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← smul_sub, ← map_sub, hw, map_nsmul, smul_comm]
  unfold reduceHom
  rw [J.map_motion, J.map_motion]
  refine Unitriangular.ext_lt fun i ↦ Fin.cases (by simp) fun k _ ↦ ?_
  rw [J.motion_succ, J.motion_succ]
  cases i using Fin.cases
  · rw [J.row_zero, J.row_zero, ← sub_eq_zero, ← map_sub, ← map_sub, hp, map_nsmul,
      map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · simp

theorem JetIndex.palette_univariate (J : JetIndex s 1 s)
    {f : MvPolynomial (Fin 1) ℤ} (hs : s ≤ D) (hd : 1 ≤ D) (hb : 1 ≤ M)
    (deg : f.totalDegree ≤ D) (hW : 0 ≤ W) (size : ‖f‖ ≤ exp W)
    (c : Color 1 (2*D*M^2) M) (j : Node 1 (2*D*M^2)) :
    Tiny (W + 7 * (D : ℝ)^2 * M^2)
      (J.motion (paint f c) (point ℤ j)) := by
  refine (J.palette_additive hs deg hW size c j).mono ?_
  push_cast
  have dh : (1:ℝ) ≤ D := by exact_mod_cast hd
  have mh : (1:ℝ) ≤ M := by exact_mod_cast hb
  have hh := le_self_pow₀ dh (by decide : 2 ≠ 0)
  have mm := le_self_pow₀ mh (by decide : 2 ≠ 0)
  have est := mul_le_mul_of_nonneg_right (dh.trans hh) (sq_nonneg (M:ℝ))
  have est' := mul_le_mul_of_nonneg_right hh (sq_nonneg (M:ℝ))
  linarith only [mm, est, est']

open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder BoxAux

theorem repeat_match {I B A : Type} [Fintype I] [Fintype B]
    {x y : B → A} {e : ℝ} (mat : Match x y e) {b : I → B} (hb : EvenFibers b) :
    Match (x ∘ b) (y ∘ b) e := by
  obtain ⟨perm, hperm⟩ := mat
  obtain ⟨u, hu⟩ := hb.exists_prod
  let n := Fintype.card I / Fintype.card B
  let t := u.trans ((perm.prodCongr (Equiv.refl (Fin n))).trans u.symm)
  refine ⟨t, ?_⟩
  have bt (i : I) : b (t i) = perm (b i) := by
    rw [← hu]
    simp [t, hu]
  let eq : {i // (x ∘ b) i ≠ (y ∘ b) (t i)} ≃ {i // x i ≠ y (perm i)} × Fin n :=
    (u.subtypeEquiv (p := fun i => (x ∘ b) i ≠ (y ∘ b) (t i))
      (q := fun a => x a.1 ≠ y (perm a.1)) (fun i => by simp [bt, hu])).trans
      ⟨fun a => (⟨a.val.1, a.property⟩, a.val.2),
       fun a => ⟨(a.1.val, a.2), a.1.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr eq, Nat.card_prod, Nat.cast_mul, Fintype.card_congr u,
    Fintype.card_prod, Nat.cast_mul, ← mul_assoc, Nat.card_fin, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right hperm (Nat.cast_nonneg _)

theorem repeated_boundary {L δ : ℝ} (sc : Scales s L δ)
    {z : G s ℤ} (hz : Tiny (L/2) z)
    {I : Type} [Fintype I] {b : I → Box s L} (hb : EvenFibers b) :
    Match (fun i => (b i).val) (fun i => (b i).val * z) (exp (-(δ/2))) := by
  refine repeat_match (x := Box.val) (y := fun i => i.val * z) ?_ hb
  apply Match.symm
  apply Box.match_right sc
  refine bound_dil_sub fun r => (hz r.i r.j).trans (exp_le_exp.mpr ?_)
  have hr : (1 : ℝ) ≤ r.step := by exact_mod_cast r.step_pos
  have eq := le_mul_of_one_le_left sc.L_nonneg hr
  linarith only [sc.large_gap, sc.d_nonneg, eq]

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

theorem integral_box {L : ℝ} (hL : 0 ≤ L) (g : Box s L) :
    Tiny ((s : ℝ) * L) g.val := by
  apply Tiny.of_entry (by positivity)
  intro r
  rw [Box.entry_val, Int.cast_natCast, abs_of_nonneg (by positivity)]
  refine (g.coord_lt r).le.trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r.step_le) hL

/-- Bounds both masks in the final repair. No size bound on g or u none appears. -/
theorem nested_small {p : Params} {P : PacketSys (G p.s ℤ)}
    {L V : ℝ} (S : Pad p P L) (hL : 0 ≤ L)
    (budget : 2 * (p.s : ℝ) + p.s * L + p.X ^ 2 + W ≤ V)
    (hW : 0 ≤ W) (u : p.Label → G p.s ℤ)
    (small : ∀ l, Tiny W (u (some l)))
    (g : G p.s ℤ) (k : S.I) (l : p.primes) :
    Tiny V (S.mask k * reduce l (g * u none)) ∧
    Tiny V (S.mask k * reduce l g * u (some l)) := by
  have z := integral_box hL (S.box k)
  have sp : 0 ≤ (p.s:ℝ) := by positivity
  constructor
  · exact (z.mul (p.tiny_reduce l (g * u none))).mono (by linarith only [budget, hW, sp])
  · exact ((z.mul (p.tiny_reduce l g)).mul (small l)).mono (by linarith only [budget])

/-- Insert the actual painted Taylor matrices into the two-box excursion.
    All conditions on the coefficient norm are additive in log scale.
    Both directions use the same indexing at every label. -/
theorem nested_palette {p : Params} {P : PacketSys (G p.s ℤ)}
    {L Lb Lf V Wt Wh δb δf h e err : ℝ} (S : Pad p P L) (hL : 0 ≤ L)
    {I B : Type} [Fintype I] [Fintype B] {b : B → Box p.s Lb}
    (hb : EvenFibers b) (scb : Scales p.s Lb δb)
    (margin : (p.s : ℝ) * L ≤ Lb/2)
    {x : I → G p.s ℤ} {g : I → Box p.s Lf} (hg : EvenFibers g)
    (scf : Scales p.s Lf δf) {cost : p.Label → ℝ}
    (hx : ∀ i, Tiny (p.X ^ 10) (x i))
    (ride : S.routing.ride x (Box.val ∘ g) cost err)
    (he : 0 ≤ e)
    (repair : ∀ (l : p.primes) {z w : G p.s ℤ}, Tiny V z → Tiny V w →
      reduceHom p.s l z = reduceHom p.s l w →
      IdTrip P l (fun j => (b j).val * z) (fun j => (b j).val * w) h e)
    (J : JetIndex p.s 1 p.s) (f : p.Label → MvPolynomial (Fin 1) ℤ)
    (hs : p.s ≤ D) (hd : 1 ≤ D) (hm : 1 ≤ M)
    (degree : ∀ i, (f i).totalDegree ≤ D)
    (normT : ‖f none‖ ≤ exp Wt) (normH : ∀ l, ‖f (some l)‖ ≤ exp Wh)
    (wt : 0 ≤ Wt) (wh : 0 ≤ Wh)
    (div : ∀ l : p.primes, ∃ w, f (some l) - f none = (l.val ^ p.s) • w)
    (far : Wt + 7 * (D:ℝ)^2 * M^2 ≤ Lf/2)
    (budget : 2 * (p.s : ℝ) + p.s * L + p.X ^ 2 + (Wh + 7 * (D:ℝ)^2 * M^2) ≤ V)
    (color : Color 1 (2*D*M^2) M) (j : Node 1 (2*D*M^2)) :
    let u (i) := J.motion (paint (f i) color) (point ℤ j)
    let src := fun (_ : p.Label) (z : (I × S.I) × B) => (b z.2).val
    let dst := fun (a : p.Label) (z : (I × S.I) × B) =>
      (b z.2).val * (S.enc a (g z.1.1).val z.1.2 * u a)
    let c := connectorCost p + cost + labelCost 0 h
    let d := exp (-(δb/2)) + (connectorLeak p + (err + exp (-(δf/2)))) + e
    FamilyTrip P Subtype.val src dst c d ∧ FamilyTrip P Subtype.val dst src c d := by
  intro u src dst c d
  have t : Tiny (Lf/2) (u none) :=
    (J.palette_univariate hs hd hm (degree none) wt normT color j).mono far
  have q (l) : Tiny (Wh + 7 * (D:ℝ)^2 * M^2) (u (some l)) :=
    J.palette_univariate hs hd hm (degree _) wh (normH l) color j
  exact nestedPads S (Box.val ∘ b) hx ride
    (fun k => repeated_boundary scb ((integral_box hL (S.box k)).mono margin) hb)
    he repair u (repeated_boundary scf t hg)
    (fun l => J.palette_congr color j l (div l))
    (fun i => nested_small S hL budget (by positivity) u q (g i).val)

/-- The one-variable Taylor ordering needs exactly s columns. -/
def singleJetIndex (s : ℕ) : JetIndex s 1 s where
  power i := Finsupp.single 0 (s - i.val - 1)
  lt i := by rw [Finsupp.degree_single]; omega
  anti := by
    intro i j h
    simp only [Finsupp.degree_single]
    omega
  inj := by
    intro i j h
    have z := congrArg (fun v : Multi 1 => v.degree) h
    simp only [Finsupp.degree_single] at z
    omega
  cover u hu := by
    have eq : Finsupp.single 0 (u 0) = u := by
      apply Finsupp.ext
      intro i
      fin_cases i
      simp
    have e : u.degree = u 0 := by
      conv_lhs => rw [← eq, Finsupp.degree_single]
    rw [e] at hu
    refine ⟨⟨s - u 0 - 1, by omega⟩, ?_⟩
    change Finsupp.single 0 (s - (s - u 0 - 1) - 1) = u
    rw [show s - (s - u 0 - 1) - 1 = u 0 by omega, eq]

/-- The denominator of the jet shifts need not be a unit modulo l. -/
theorem palette_div_of_additive {A : Type} [CommRing A] (encode : A →+ MvPolynomial (Fin 1) ℤ)
    (x y : A) (l : ℕ) (div : (l : A)^s ∣ x - y) :
    ∃ w, encode y - encode x = (l^s) • w := by
  obtain ⟨w, hw⟩ := div
  refine ⟨encode (-w), ?_⟩
  rw [← map_sub, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_neg, ← hw, neg_sub]

#print axioms singleJetIndex
#print axioms palette_div_of_additive
#print axioms nested_palette
#print axioms nested_small
#print axioms JetIndex.palette_univariate
#print axioms repeated_boundary
#print axioms JetIndex.palette_additive
#print axioms JetIndex.palette_congr
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

