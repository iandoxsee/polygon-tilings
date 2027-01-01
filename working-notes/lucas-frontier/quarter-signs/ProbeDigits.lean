import ProbeSaving

/- Archimedean input to ProbeSaving for the actual translated digit factors.
   A monomial is given by its list of variable indices with repetitions. -/
noncomputable section
namespace LucasTail.Probe
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.Transcendence.Arith
open Real NumberField MvPolynomial

variable {K : Type} [Field K] [NumberField K] {σ : Type} {n k : ℕ}
variable {W : ℝ} {v : Place K} {z : σ → 𝓞 K}

def affine (z : σ → 𝓞 K) (a : σ) : MvPolynomial σ (𝓞 K) := C (z a) + X a

def digit (z : σ → 𝓞 K) (b : σ) (d : Fin n → σ) :=
  ∑ i, affine z (d i) * affine z b ^ i.val

def rowMono (z : σ → 𝓞 K) (m : Fin k → σ) :=
  ∏ j, affine z (m j)

lemma val_one : val v 1 = 1 := by change v.abv ((1 : 𝓞 K) : K) = 1; simp

lemma affine_cost (hw : 0 ≤ W) (hz : ∀ a, val v (z a) ≤ exp W) (a : σ) :
    l1 (val v) 1 (affine z a) ≤ exp (W+1) := by
  refine (map_add_le_add (l1 (val v) 1) (C (z a)) (X a)).trans ?_
  rw [l1_C, l1_X, val_one, exp_add]
  simp only [Pi.one_apply, NNReal.coe_one, mul_one]
  linarith only [hz a, one_le_exp hw, mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos W).le]

lemma mono_cost (hw : 0 ≤ W) (hz : ∀ a, val v (z a) ≤ exp W) (m : Fin k → σ) :
    l1 (val v) 1 (rowMono z m) ≤ exp ((k : ℝ) * (W+1)) := by
  have bound (s : Finset (Fin k)) :
      l1 (val v) 1 (∏ j ∈ s, affine z (m j)) ≤ exp ((s.card : ℝ) * (W+1)) := by
    induction s using Finset.induction_on with
    | empty => simp [val_one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, exp_add, mul_comm (exp _)]
      exact (map_mul_le_mul ..).trans
        (mul_le_mul (affine_cost hw hz _) ih (apply_nonneg _ _) (exp_pos _).le)
  simpa only [rowMono, Finset.card_univ, Fintype.card_fin] using bound Finset.univ

lemma digit_cost (hw : 0 ≤ W) (hz : ∀ a, val v (z a) ≤ exp W) (b : σ) (d : Fin n → σ) :
    l1 (val v) 1 (digit z b d) ≤ exp ((n : ℝ) * (W+2)) := by
  have each (i : Fin n) :
      l1 (val v) 1 (affine z (d i) * affine z b ^ i.val) ≤ exp ((n : ℝ) * (W+1)) := by
    have hp : l1 (val v) 1 (affine z b ^ i.val) ≤ exp (W+1) ^ i.val := by
      by_cases h : i.val = 0
      · simp [h, val_one]
      exact (map_pow_le_pow _ _ h).trans
        (pow_le_pow_left₀ (apply_nonneg _ _) (affine_cost hw hz b) _)
    refine (map_mul_le_mul ..).trans
      ((mul_le_mul (affine_cost hw hz _) hp (apply_nonneg _ _) (exp_pos _).le).trans ?_)
    rw [← pow_succ', exp_nat_mul]
    exact pow_le_pow_right₀ (one_le_exp (by linarith)) i.isLt
  refine (MvPolynomial.map_sum_le_sum ..).trans ((Finset.sum_le_sum (fun i _ => each i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (n : ℝ) * (W+2) = n + n * (W+1) by ring, exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp n]) (exp_pos _).le

variable {ε : ℝ} {E T J : ℕ}

lemma row_cost (F : Form σ E) (j : Fin 3) (hT : 0 < T)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/2)
    (nPos : ∀ x, 0 < F.n j x) (hk : k ≤ F.L ε T J j) (hw : 0 ≤ W) :
    (∑ i, (quota' ε T J i : ℝ) * ((F.n j i : ℝ) * (W+2) + 1)) + k * (W+1) ≤
      (T : ℝ) * ((F.K + 2 : ℝ) * (W+3)) := by
  have h : (F.degH ε T J j : ℝ) + k ≤ (F.K + 2 : ℝ) * T :=
    (add_le_add le_rfl (Nat.cast_le.mpr hk)).trans ((budget F hε hT j).trans
      (mul_le_mul_of_nonneg_right (add_le_add (mu_le F hε' j) le_rfl) (Nat.cast_nonneg _)))
  rw [mul_left_comm (T : ℝ), ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (show 0 ≤ W+3 by linarith))
  rw [add_mul, Form.degH, Nat.cast_sum, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr (nPos i)]) (Nat.cast_nonneg _)

/-- Input is just the coordinate house, the high-power factor value, and a
    single scalar inequality for the full digit degree budget. -/
theorem digitArch (F : Form σ E) (j : Fin 3) (b : σ)
    (d : ∀ i, Fin (F.n j i) → σ) (m : Fin k → σ)
    (hT : 0 < T) (hε : 0 ≤ ε) (hε' : ε ≤ 1/2)
    (nPos : ∀ x, 0 < F.n j x) (hk : k ≤ F.L ε T J j) (hw : 0 ≤ W)
    (v : InfinitePlace K) (hz : ∀ a, val (.inf v) (z a) ≤ exp W)
    (x : Fin E) (H D : ℝ)
    (budgetH : (F.K + 2 : ℝ) * (W+3) ≤ 1.001 * H)
    (hc : val (.inf v) (∑ i, z (d x i) * z b ^ i.val) ≤
        exp ((F.n j x : ℝ) * W - D / powIdx x)) :
    ArchData (fun i => digit z b (d i)) (rowMono z m) x ε T J v H D := by
  refine ⟨(fun i => (F.n j i : ℝ) * (W+2)), k * (W+1),
    (row_cost F j hT hε hε' nPos hk hw).trans
      (mul_le_mul_of_nonneg_left budgetH (Nat.cast_nonneg _)),
    fun i => digit_cost hw hz b (d i), mono_cost hw hz m, ?_⟩
  simp only [digit, affine, map_sum, map_mul, map_add, map_pow, constantCoeff_C,
    constantCoeff_X, add_zero]
  exact hc.trans (exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) (F.n j x)]))

#print axioms digitArch
end LucasTail.Probe

