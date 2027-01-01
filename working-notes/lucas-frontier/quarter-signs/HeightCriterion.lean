import IntegralCertificates
import ProbeDigits
import OAI.NumberTheory.ABC.Rational.ProbesDimensions
import OAI.NumberTheory.ABC.Effective.Bounds

/- Local arithmetic to one-target price contradiction.
   Dimension estimates adapted from openai/math a2bbc6fd,
   ABC.Effective.Rational.Estimates, Apache 2.0. -/
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Rational ABC.Rational.Probes ABC.Effective NumberField Real MvPolynomial
open Vojta.Unbounded.LinearForms.HorizontalPacket
open Transcendence.PolyAction Transcendence.Arith Transcendence.Arith.Gauge
open LucasTail.Probe

section
variable (C : Params)

private lemma power {j : ℕ} (hj : j ≤ 10000) : (C.k : ℝ) ^ j ≤ C.X :=
  (pow_le_pow_right₀ C.one_le_k hj).trans C.k_pow_le

private lemma X_big : 101 ≤ C.X :=
  ((by norm_num : (101 : ℝ) ≤ 10 ^ 10).trans C.s_lo).trans
    (C.s_le_k.trans C.k_le_X)

private lemma digit_square_le_degree : C.k ^ 2 ≤ C.T := by
  have h : C.X ≤ C.T :=
    ((C.X_le_H.trans (le_self_pow₀ C.one_le_H (by decide : 3 ≠ 0))).trans C.q_lo).trans C.T_lo
  exact_mod_cast (power C (by decide : 2 ≤ 10000)).trans h

private lemma length_bound_le_degree : C.s ^ 6 + 2 ≤ C.T := by
  refine le_trans ?_ (digit_square_le_degree C)
  have h : C.s ^ 6 ≤ C.k := by
    exact_mod_cast (pow_le_pow_right₀ C.one_le_s (by decide : 6 ≤ 300)).trans C.s_pow
  have k2 : 2 ≤ C.k := by
    exact_mod_cast ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans C.s_lo).trans C.s_le_k
  exact (add_le_add h k2).trans (by rw [← two_mul, sq]; exact Nat.mul_le_mul_right _ k2)

/-- For the counts of rows and columns. -/
private lemma log_dimension_bound {n : ℕ} (hn : 0 < n)
    (h : n ≤ C.T ^ (C.k ^ 5)) : log n ≤ C.X ^ 5 := by
  have est : log C.T ≤ C.X ^ 2 := by
    refine (log_le_log C.T_pos C.T_hi).trans ?_
    rw [log_pow, Nat.cast_ofNat, sq]
    exact mul_le_mul_of_nonneg (by linarith only [X_big C]) C.log_H (by norm_num) C.X_pos.le
  refine (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr h)).trans ?_
  rw [Nat.cast_pow, log_pow, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_right₀ C.one_le_X (by decide : 3 ≤ 5))
  rw [pow_succ' C.X 2]
  exact mul_le_mul_of_nonneg (power C (by decide)) est (by positivity) (sq_nonneg _)

end

structure Setup extends Params where
  eps : ℝ
  pos : 0 < eps
  small : eps ≤ 1/100
  big : 40 ≤ eps * log s

def Setup.par (p : Setup) : Param where
  s := p.s
  k := p.k
  eps := p.eps
  epos := p.pos
  ele := p.small.trans (by norm_num)
  sbig := p.big
  klim := (pow_le_pow_right₀ p.one_le_s (by decide : 10 ≤ 300)).trans p.s_pow

variable {K : Type} [Field K] [NumberField K] {σ : Type} {E : ℕ}
variable {ε : ℝ} {T J : ℕ}

def expanded (z : σ → 𝓞 K) (G : MvPolynomial σ ℤ) :=
  translate z (MvPolynomial.map (Int.castRingHom (𝓞 K)) G)

def rowPoly (F : Form σ E) (ε : ℝ) (T J : ℕ) (z : σ → 𝓞 K) (a : Fin 3)
    (r : F.Row ε T J) : MvPolynomial σ (𝓞 K) :=
  if r.1 = a then expanded z (monomial r.2.val 1) else 0

omit [NumberField K] in
lemma entry (F : Form σ E) (z : σ → 𝓞 K) (a : Fin 3)
    (r : F.Row ε T J) (c : Mon σ J) :
    probe F ε T J z a r c = coeff c.val
      (powers ε T J (expanded z ∘ F.g a) * rowPoly F ε T J z a r) := by
  simp only [probe, Matrix.of_apply, entryPoly, rowPoly]
  split
  · rw [value, coe_eval₂Hom, ← eval_map, ← hasse_map, ← coeff_translate]
    simp only [Form.h, expanded, powers, Function.comp_apply, map_mul, map_prod, map_pow]
  · simp

omit [NumberField K] in
lemma modProbe (F : Form σ E) {z w : σ → 𝓞 K} {l : 𝓞 K}
    (eq : ∀ i, l ∣ z i - w i) (a : Fin 3) (r : F.Row ε T J) (c : Mon σ J) :
    l ∣ probe F ε T J z a r c - probe F ε T J w a r c := by
  let I := Ideal.span {l}
  have h : (fun i => Ideal.Quotient.mk I (z i)) = fun i => Ideal.Quotient.mk I (w i) :=
    funext fun i => Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (eq i))
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I := I)).mp
  simp only [probe, Matrix.of_apply, value, map_eval₂Hom, h]

variable (p : Setup) (c : p.par.Code)
local notation "F₀" => digitForm c
local notation "J₀" => p.par.J p.T
local notation "Rows" => Form.Row (digitForm c) p.eps p.T J₀
local notation "Cols" => Mon p.par.Axis J₀

def Costs (z : p.par.Axis → 𝓞 K) (h : ℝ) : Prop :=
  ∀ (v : InfinitePlace K) (a : Fin 3) (r : Rows), ∃ (A : Fin p.par.E → ℝ) (B : ℝ),
    (∑ i, (quota' p.eps p.T J₀ i : ℝ) * A i) + B ≤ 3*h ∧
    (∀ i, l1 (val (.inf v)) 1 (expanded z ((digitForm c).g a i)) ≤ exp (A i)) ∧
    l1 (val (.inf v)) 1 (rowPoly F₀ p.eps p.T J₀ z a r) ≤ exp B

private lemma upper (z : p.par.Axis → 𝓞 K) (h : ℝ) (cost : Costs p c z h)
    (a : Fin 3) (v : Place K) (r : Rows) (j : Cols) :
    v.abv (probe F₀ p.eps p.T J₀ z a r j : K) ≤ exp (arch v (3*h)) := by
  cases v with
  | fin v =>
    rw [arch_eq_zero (v := Place.fin v) (Place.not_isInf_fin v), exp_zero]
    exact v.abv_le_one _
  | inf v =>
    rw [entry, arch_eq (v := Place.inf v) rfl]
    obtain ⟨A,B,le,hg,hp⟩ := cost v a r
    let g := expanded z ∘ (digitForm c).g a
    let u := rowPoly F₀ p.eps p.T J₀ z a r
    have step := (coeff_weight_le_l1 (val (.inf v)) 1 j.val (powers p.eps p.T J₀ g * u)).trans
      ((map_mul_le_mul ..).trans (mul_le_mul (l1_powers (.inf v) 1 g hg)
        hp (apply_nonneg _ _) (exp_pos _).le))
    rw [← exp_add] at step
    simpa only [radiusWeight_one, mul_one] using! step.trans (exp_le_exp.mpr le)


private lemma monoBound (z : σ → 𝓞 K) (v : Place K) (d : σ →₀ ℕ)
    {W : ℝ} (hw : 0 ≤ W) (hz : ∀ j, val v (z j) ≤ exp W) :
    l1 (val v) 1 (expanded z (monomial d 1)) ≤ exp ((d.degree : ℝ) * (W+1)) := by
  classical
  simp only [monomial_eq, map_one, one_mul, Finsupp.prod, expanded, map_prod, map_pow,
    map_X, translate_X, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  induction d.support using Finset.induction_on with
  | empty => simp [val_one]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, exp_add, exp_nat_mul]
    refine (map_mul_le_mul ..).trans (mul_le_mul ?_ ih (apply_nonneg _ _) (by positivity))
    by_cases h : d x = 0
    · simp [h, val_one]
    exact (map_pow_le_pow _ _ h).trans (pow_le_pow_left₀ (apply_nonneg _ _) (affine_cost hw hz x) _)

private lemma bill (z : p.par.Axis → 𝓞 K) (v : InfinitePlace K)
    (a : Fin 3) (r : Rows) {W : ℝ} (hw : 0 ≤ W)
    (hz : ∀ j, val (.inf v) (z j) ≤ exp W) :
    let A := fun x => (((digitForm c).n a x : ℝ) * (W+2))
    ∃ B : ℝ, (∑ i, (quota' p.eps p.T J₀ i : ℝ) * (A i + 1)) + B ≤
        (p.T : ℝ) * (((digitForm c).K + 2 : ℝ) * (W+3)) ∧
      (∀ i, l1 (val (.inf v)) 1 (expanded z ((digitForm c).g a i)) ≤ exp (A i)) ∧
      l1 (val (.inf v)) 1 (rowPoly F₀ p.eps p.T J₀ z a r) ≤ exp B := by
  let k := (digitForm c).L p.eps p.T J₀ a
  refine ⟨k * (W+1), row_cost F₀ a (Nat.cast_pos.mp p.T_pos) p.pos.le
    (p.small.trans (by norm_num)) (fun _ => Nat.succ_pos _) le_rfl hw, ?_, ?_⟩
  · intro i
    change l1 _ _ (expanded z (Digits.poly none (coord c a i))) ≤ exp ((len c a i : ℝ) * (W+2))
    simp only [expanded, Digits.poly, map_sum, map_mul, map_pow, map_X, translate_X]
    exact digit_cost hw hz none (coord c a i)
  · unfold rowPoly
    split
    · next eq =>
      refine (monoBound z (.inf v) r.2.val hw hz).trans (exp_le_exp.mpr ?_)
      have le : r.2.val.degree ≤ k := r.2.le.trans (by rw [eq])
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)
    · simp [le_of_lt (exp_pos _)]

private lemma truncation : 3 * (J₀ : ℝ) + 1 ≤ p.eps * p.T := by
  have j : (J₀ : ℝ) ≤ p.par.rho * p.T :=
    Nat.floor_le (mul_nonneg p.par.rho_pos.le (Nat.cast_nonneg _))
  have sT : (p.par.s : ℝ) ≤ p.T := p.s_le_k.trans
    ((le_self_pow₀ p.one_le_k (by decide : 2 ≠ 0)).trans
      (by exact_mod_cast digit_square_le_degree p.toParams))
  have low := p.par.s_mul.trans (mul_le_mul_of_nonneg_left sT p.par.epos.le)
  change 3 * (J₀ : ℝ) + 1 ≤ p.par.eps * p.T
  linarith only [low, j.trans (mul_le_mul_of_nonneg_right p.par.rho_le (Nat.cast_nonneg p.T))]

/-- Data still to be produced from the arithmetic and simultaneous transport.
    No saving, decode, certificate or prime-supply hypothesis occurs here. -/
structure Inputs (a : Fin 3 → K) (rad : Place K → ℝ) where
  h : p.Label → ℝ
  target : h none = p.height none
  floor (i) : p.height i ≤ h i
  gap (l : p.primes) : p.σ.separation * h (some l) ≤ h none
  z : p.Label → p.par.Axis → 𝓞 K
  add (i) : value (z i) ((digitForm c).a 0) + value (z i) ((digitForm c).a 1) =
    value (z i) ((digitForm c).a 2)
  nz (i j) : value (z i) ((digitForm c).a j) ≠ 0
  congr (l : p.primes) (j) : (l.val : 𝓞 K) ^ p.s ∣ z none j - z (some l) j
  W : p.Label → ℝ
  nonneg (i) : 0 ≤ W i
  house (i) (v : InfinitePlace K) (j) : val (.inf v) (z i j) ≤ exp (W i)
  budget (i) : (p.T : ℝ) * (((digitForm c).K + 2 : ℝ) * (W i+3)) ≤ 3*h i
  tight : ((digitForm c).K + 2 : ℝ) * (W none+3) ≤ 1.001 * p.H
  x : Fin p.par.E
  top : 300 ≤ powIdx x
  high (v : InfinitePlace K) (j : Fin 3) :
    val (.inf v) (value (z none) ((digitForm c).g j x)) ≤
      exp (((digitForm c).n j x : ℝ) * W none - (p.H + 1 - log (v (a j))) / powIdx x)
  mass (v : FinPlace K) : ∃ (j : Fin 3) (w : Fin p.par.E → ℝ),
    (∀ y, 0 ≤ w y) ∧
    (∑ y, (powIdx y : ℝ) * w y) = -logs a (.fin v) ∧
    (∑ y, w y) ≤ rad (.fin v) + (∑ y, (powIdx y : ℝ) * w y) / 300 ∧
    ∀ y, v.abv ((value (z none) ((digitForm c).g j y) : 𝓞 K) : K) ≤ exp (-w y)
  shape : Shape p.s p.s
  route : ∀ A : Fin p.σ.n → p.par.Axis → ℤ, (∀ j x, |A j x| = 1) →
    ∀ P : Families p.s p.s, P.Strong shape p.σ.a p.q →
      Nonempty (Route p.toParams h (shift p.toParams A z) P)

set_option maxHeartbeats 1600000 in
theorem heightCriterion (a : Fin 3 → K) (ha : a 0 + a 1 = a 2)
    (balanced : ∀ v : InfinitePlace K, max (v (a 0)) (v (a 1)) = exp p.H)
    (rad : Place K → ℝ) {R : ℝ} (hr : HasMean rad R)
    (radInf : ∀ v, rad (.inf v) = 0)
    (w : Inputs p c a rad) : (0.982 - 18*p.eps) * p.H < R := by
  classical
  by_contra! bad
  have fit := Probes.fits c (digit_square_le_degree p.toParams)
  have hJ := truncation p
  have cost (i) : Costs p c (w.z i) (w.h i) := by
    intro v j r
    obtain ⟨B, hb, hg, hu⟩ := bill p c _ v j r (w.nonneg i) (w.house i v)
    refine ⟨fun x => ((digitForm c).n j x : ℝ) * (w.W i+2), B, ?_, hg, hu⟩
    refine le_trans ?_ (hb.trans (w.budget i))
    exact add_le_add (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)) le_rfl
  have const (j y) : constantCoeff (expanded (w.z none) ((digitForm c).g j y)) =
      value (w.z none) ((digitForm c).g j y) := by
    rw [expanded, constantCoeff_translate, eval_map]; rfl
  let d : LooseProbeData K p.σ p.Label :=
    { Row := Rows
      Col := Cols
      Alt := Fin 3
      first := 0
      another := ⟨1, by decide⟩
      halt := le_trans (by norm_num) p.σ.hS
      h := w.h
      h_pos i := (p.height_pos i).trans_le (w.floor i)
      probe i := probe F₀ p.eps p.T J₀ (w.z i)
      upper i := upper p c (w.z i) (w.h i) (cost i)
      disjoint i l hl r j ne j' := by
        simp only [probe, Matrix.of_apply, entryPoly] at ne ⊢
        split at ne
        · next h => rw [ite_eq_right (show r.1 ≠ l from h ▸ Ne.symm hl), map_zero]
        · simp at ne
      aspect := fit.aspect.trans (add_le_add (by
        change (p.k : ℝ)^5 ≤ (p.k ^ 6 : ℕ)
        rw [Nat.cast_pow]
        exact pow_le_pow_right₀ p.one_le_k (by decide)) le_rfl) }
  have hH : 1000 ≤ p.H := ((by norm_num : (1000 : ℝ) ≤ 10^10).trans p.s_lo).trans
    (p.s_le_k.trans (p.k_le_X.trans p.X_le_H))
  have saving : d.Saves none := by
    refine saves d none a ha rad hr radInf bad hH w.target p.pos.le p.small hJ w.x w.top
      (fun j => j) (fun j => expanded (w.z none) ∘ (digitForm c).g j)
      (rowPoly F₀ p.eps p.T J₀ (w.z none)) Mon.val Mon.le
      (fun j r k => entry F₀ (w.z none) j r k) balanced ?_ ?_
    · intro v j r
      obtain ⟨B, hb, hg, hu⟩ := bill p c _ v j r (w.nonneg none) (w.house none v)
      refine ⟨_, B, hb.trans (mul_le_mul_of_nonneg_left w.tight (Nat.cast_nonneg _)), hg, hu, ?_⟩
      rw [Function.comp_apply, const]
      exact (w.high v j).trans (exp_le_exp.mpr
        (sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) le_rfl))
    · simpa only [Function.comp_apply, const] using w.mass
  have ctl : Controlled p.toParams d :=
    ⟨w.target, w.floor, w.gap,
      log_dimension_bound _ Fintype.card_pos fit.row,
      log_dimension_bound _ Fintype.card_pos fit.col, saving,
      fun l a r j => modProbe F₀ (fun x =>
        (dvd_pow_self _ (NeZero.ne p.s)).trans (w.congr l x)) a r j⟩
  have axis : Fintype.card p.par.Axis ≤ p.Q :=
    (axis_le p.par).trans (pow_le_pow_right₀ (NeZero.pos p.k) (by decide : 2 ≤ 3))
  refine impossible d ctl w.z axis ?_ w.shape w.route
  let : NeZero p.par.s := inferInstanceAs (NeZero p.s)
  have cert := certificates p.par F₀ (digitsScalable c) w.z w.add w.nz p.T
    (length_bound_le_degree _) ((axis_le _).trans (digit_square_le_degree _))
  refine cert.mono ?_
  rintro l ⟨inst, red, h⟩
  refine ⟨inst, red, fun i => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact h i

#print axioms heightCriterion
end OAI.NumberTheory.Lucas
