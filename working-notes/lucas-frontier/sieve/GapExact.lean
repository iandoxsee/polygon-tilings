import GapSize

/-! From coefficient bounds to the full exact-relation branch. -/
noncomputable section
open NumberField Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

def weighted (P : ℤ[X]) (R : ℝ) :=
  ∑ i ∈ range (P.natDegree+1), |(P.coeff i:ℝ)| / R^i

theorem size_of_weighted {P : ℤ[X]} {r : ℕ} {M R : ℝ}
    (hp : P.natDegree ≤ r) (hr : 1 ≤ R) (hb : weighted P R ≤ M/R^r) :
    size P ≤ M := by
  have hR := zero_lt_one.trans_le hr
  apply le_trans _ ((le_div_iff₀ (pow_pos hR r)).mp hb)
  unfold weighted
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ r := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hp
  have hm := pow_le_pow_right₀ hr hi'
  exact (div_mul_cancel₀ _ (pow_pos hR i).ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hm (by positivity))

def bits (n : ℕ) := Real.logb 2 ((n:ℝ)+1)

/-- Unweighted consequences of (4), stated in bits. -/
structure CoeffBounds (m : ℤ) (F A B : ℤ[X]) (d r : ℕ) (C ρ : ℝ) : Prop where
  m_bound : |(m:ℝ)| ≤ 2^(2*C)
  f_bound : size F ≤ 2^(2*C+d+d*ρ)
  a_bound : size A ≤ 2^(ell d r (bits r) C ρ + bits r + (d:ℝ)/2)
  b_bound : size B ≤ 2^(ell d r (bits r) C ρ + bits r)

variable {m : ℤ} {F A B : ℤ[X]} {d r : ℕ} {C ρ : ℝ}

theorem product_bits {X Y x y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : X ≤ 2^x) (hy : Y ≤ 2^y) :
    X*Y^2 ≤ 2^(x+(y+y)) := by
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← sq]
  exact mul_le_mul hx (pow_le_pow_left₀ hY hy _) (sq_nonneg _) (hX.trans hx)

theorem relation_bound (hp : 0 ≤ ρ) (h : CoeffBounds m F A B d r C ρ)
    (hn : relation m F A B ≠ 0) :
    Real.logb 2 (size (relation m F A B)) ≤ J d r (bits r) C ρ := by
  have ha := product_bits (abs_nonneg _) (size_nonneg A) h.m_bound h.a_bound
  have hb := product_bits (size_nonneg F) (size_nonneg B) h.f_bound h.b_bound
  let j := J d r (bits r) C ρ
  have h₁ : |(m:ℝ)| * size A^2 ≤ 2^(j-1) := by
    apply ha.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold j J
    linarith [show 0 ≤ (d:ℝ)*ρ from by positivity]
  have h₂ : size F * size B^2 ≤ 2^(j-1) := by
    apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold j J
    linarith [show 0 ≤ (d:ℝ)*ρ from by positivity]
  have h₃ : 2^(j-1) + (2:ℝ)^(j-1) = 2^j := by
    rw [← two_mul,Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
    ring
  have h₄ := (size_relation m F A B).trans ((add_le_add h₁ h₂).trans_eq h₃)
  have h₅ := Real.logb_le_logb_of_le (show 1 < (2:ℝ) by norm_num) (size_pos hn) h₄
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at h₅
  exact h₅

variable {K : Type*} [Field K] [NumberField K] {z c y : K}

theorem local_exact (hz : z ≠ 0) (hp : 0 ≤ ρ)
    (hc : c^2 = (m:K)) (hy : y^2 = F.eval₂ (Int.castRingHom K) z)
    (hf : HasOddRoot F) (hb : B ≠ 0) (h : CoeffBounds m F A B d r C ρ)
    {b : Bool} (he : candidate c y z A B b = 0) (v : View K) :
    up v z ≤ J d r (bits r) C ρ * share v - logAt v (relation m F A B).leadingCoeff := by
  have hn := relation_ne_zero (m := m) (A := A) hf hb
  apply (local_root hz hn (relation_root hc hy he) v).trans
  have hs : 0 ≤ share v := by cases v <;> simp only [share] <;> positivity
  exact sub_le_sub (mul_le_mul_of_nonneg_right (relation_bound hp h hn) hs) le_rfl
