import GapFinite

/-! Normalizing the ordinary local estimates in bits. -/
noncomputable section
open NumberField Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

/-- Two bounds in ordinary absolute values. The fallback bound is squared
to permit an odd degree without real exponents on the place value. -/
structure Ordinary (u q x e : ℝ) (r d k : ℕ) (a b : Bool) : Prop where
  basic : (u*q^k)^2 ≤ ((2:ℝ)^e)^2 * (max x 1)^(r*2+d)
  matched : x ≤ 1 → a = b → u*q^k ≤ (2:ℝ)^e*x^(r+k)

theorem normalize {u q x e t : ℝ} {r d k : ℕ} {a b : Bool}
    (hu : 0 < u) (hq : 0 < q) (hx : 0 < x) (ht : 0 ≤ t)
    (h : Ordinary u q x e r d k a b) :
    t*Real.log u ≤ t*(e*Real.log 2) + ((r:ℝ)+d/2)*max (t*Real.log x) 0 -
      ((r:ℝ)+k)*(if a=b then max (-(t*Real.log x)) 0 else 0) - k*(t*Real.log q) := by
  have h2 : 0 < (2:ℝ)^e := by positivity
  have h₁ := Real.log_le_log (show 0 < (u*q^k)^2 by positivity) h.basic
  have hx' : 0 < max x 1 := hx.trans_le (le_max_left _ _)
  rw [Real.log_pow,Real.log_mul hu.ne' (pow_pos hq _).ne',Real.log_pow,Real.log_mul
    (pow_pos h2 _).ne' (pow_pos hx' _).ne',Real.log_pow,Real.log_rpow (by norm_num),
    Real.log_pow] at h₁
  push_cast at h₁
  rcases le_total x 1 with hsmall|hlarge
  · have hn := mul_nonpos_of_nonneg_of_nonpos ht (Real.log_nonpos hx.le hsmall)
    rw [max_eq_right hsmall,Real.log_one] at h₁
    rw [max_eq_right hn]
    by_cases hab : a=b
    · have h₂ := Real.log_le_log (mul_pos hu (pow_pos hq k)) (h.matched hsmall hab)
      rw [Real.log_mul hu.ne' (pow_pos hq _).ne',Real.log_pow,
        Real.log_mul h2.ne' (pow_pos hx _).ne',Real.log_rpow (by norm_num),Real.log_pow] at h₂
      push_cast at h₂
      rw [if_pos hab, max_eq_left (neg_nonneg.mpr hn)]
      linarith only [mul_le_mul_of_nonneg_left h₂ ht]
    · rw [if_neg hab]
      linarith only [mul_le_mul_of_nonneg_left h₁ ht]
  · have hn := mul_nonneg ht (Real.log_nonneg hlarge)
    rw [max_eq_left hlarge] at h₁
    rw [max_eq_left hn, max_eq_right (neg_nonpos.mpr hn),ite_self]
    linarith only [mul_le_mul_of_nonneg_left h₁ ht]

variable {K : Type*} [Field K] [NumberField K]
variable {m : ℤ} {F A B : ℤ[X]} {r s k d : ℕ} {t c y z : K}

theorem finite_ordinary (p : Approx F A B m r (r+k)) (hm : F.coeff 0 = m)
    (hF : F.natDegree ≤ d) (hA : A.natDegree ≤ r) (hB : B.natDegree ≤ r)
    (hc : c^2 = (m:K)) (hc' : c ≠ 0) (hy : y^2 = ev z F) (v : FinitePlace K) :
    ∃ a, ∀ b, Ordinary (v (candidate c y z A B b)) (v (4*(m:K))) (v z) 0 r d k a b := by
  have hex : ∃ a, v z ≤ 1 →
      v (candidate c y z A B a) * v (4*(m:K))^k ≤ v z ^ (r+k) := by
    by_cases hz : v z ≤ 1
    · obtain ⟨a,ha⟩ := finite_match v p hm hc hc' hy hz
      exact ⟨a, fun _ => ha⟩
    exact ⟨true, fun h => (hz h).elim⟩
  obtain ⟨a,ha⟩ := hex
  refine ⟨a, fun b => ⟨?_,?_⟩⟩
  · have hq : v (4*(m:K)) ≤ 1 := by simpa using fin_int v (4*m)
    rw [Real.rpow_zero,one_pow,one_mul]
    apply le_trans _ (finite_basic v hF hA hB hc hy b)
    exact pow_le_pow_left₀ (mul_nonneg (fpos v _) (pow_nonneg (fpos v _) _))
      (mul_le_of_le_one_right (fpos v _) (pow_le_one₀ (fpos v _) hq)) _
  · intro hz hab
    rw [Real.rpow_zero,one_mul,← hab]
    exact ha hz

variable {q : K}
def AtInfinity (Z : Bool → K) (q z : K) (e : ℝ) (r d k : ℕ) : Prop :=
  ∀ v : InfinitePlace K, ∃ a, ∀ b, Z b ≠ 0 → Ordinary (v (Z b)) (v q) (v z) e r d k a b

theorem normalized {Z : Bool → K} {e : ℝ}
    (hz : z ≠ 0) (hq : q ≠ 0)
    (hi : AtInfinity Z q z e r d k)
    (hf : ∀ v : FinitePlace K, ∃ a, ∀ b, Ordinary (v (Z b)) (v q) (v z) 0 r d k a b) :
    ∃ a : View K → Bool, ∀ b, Z b ≠ 0 → ∀ v, logAt v (Z b) ≤ e * share v +
      ((r:ℝ)+d/2) * up v z - ((r:ℝ)+k) * charge z a b v - k * logAt v q := by
  unfold AtInfinity at hi
  choose ai hi' using hi
  choose af hf' using hf
  refine ⟨Sum.elim ai af, ?_⟩
  intro b hb v
  have h2 := Real.log_pos (show 1 < (2:ℝ) by norm_num)
  let n : ℝ := Module.finrank ℚ K
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hn' : n ≠ 0 := degree_ne
  have eq : ∀ x l : ℝ, (l/(n*Real.log 2))*x = l*x / (n*Real.log 2) := by
    intros; ring
  cases v with
  | inl w =>
    have h := normalize (InfinitePlace.pos_iff.mpr hb) (InfinitePlace.pos_iff.mpr hq)
      (InfinitePlace.pos_iff.mpr hz) (show 0 ≤ (w.mult:ℝ)/(n*Real.log 2) by positivity)
      (hi' w b hb)
    have he : ((w.mult:ℝ)/(n*Real.log 2))*(e*Real.log 2) = e*((w.mult:ℝ)/n) := by
      field_simp
    rw [he] at h
    simp only [eq] at h
    exact h
  | inr w =>
    have h := normalize (FinitePlace.pos_iff.mpr hb) (FinitePlace.pos_iff.mpr hq)
      (FinitePlace.pos_iff.mpr hz) (show 0 ≤ 1/(n*Real.log 2) by positivity) (hf' w b)
    have he : (1/(n*Real.log 2))*(0*Real.log 2) = e*(0/n) := by ring
    rw [he] at h
    simp only [eq,one_mul] at h
    exact h

end FirstPrimes.HeightGap
end
