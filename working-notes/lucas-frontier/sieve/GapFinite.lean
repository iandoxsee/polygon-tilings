import GapTrunc

/-! The nonarchimedean approximation estimate, including primes over two. -/
noncomputable section
open NumberField Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

variable {K : Type*} [Field K] [NumberField K]
variable (v : FinitePlace K)

theorem fpos (z : K) : 0 ≤ v z := v.1.nonneg z
theorem fneg (z : K) : v (-z) = v z := v.1.map_neg z
theorem fsign (b : Bool) (z : K) : v (if b then z else -z) = v z := by
  cases b <;> simp [fneg]

theorem fadd {x y : K} {R : ℝ} (hx : v x ≤ R) (hy : v y ≤ R) : v (x+y) ≤ R :=
  (fin_ultra v x y).trans (max_le hx hy)

theorem fsub {x y : K} {R : ℝ} (hx : v x ≤ R) (hy : v y ≤ R) : v (x-y) ≤ R := by
  rw [sub_eq_add_neg]
  exact fadd v hx (by rwa [fneg])

theorem eval_finite (P : ℤ[X]) (t : K) {r : ℕ} (h : P.natDegree ≤ r) :
    v (ev t P) ≤ (max (v t) 1)^r := by
  unfold ev
  rw [eval₂_eq_sum_range]
  have h₁ : 1 ≤ max (v t) 1 := le_max_right _ _
  apply fin_sum v _ _ (by positivity)
  intro i hi
  rw [map_mul,map_pow,Int.coe_castRingHom]
  apply (mul_le_of_le_one_left (pow_nonneg (fpos v t) i) (fin_int v _)).trans
  exact (pow_le_pow_left₀ (fpos v t) (le_max_left _ _) _).trans
    (pow_le_pow_right₀ h₁ ((Nat.le_of_lt_succ hi).trans h))

theorem eval_unit (P : ℤ[X]) {t : K} (ht : v t ≤ 1) : v (ev t P) ≤ 1 := by
  simpa only [max_eq_right ht,one_pow] using eval_finite v P t le_rfl

theorem radical_unit (F : ℤ[X]) (m : ℤ) (s : ℕ) {t : K} (ht : v t < 1) :
    v (ev t (radical F m s)) = 1 := by
  let W := iterateRoot (rescale F.divX m) s
  have h₂ : v (2:K) ≤ 1 := by simpa using fin_int v 2
  have h : v (2*t*ev t W) < v 1 := by
    rw [map_one,map_mul,map_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (fpos v _) (fpos v _)) (eval_unit v W ht.le)).trans_lt
      ((mul_le_of_le_one_left (fpos v _) h₂).trans_lt ht)
  have hh : v (1+2*t*ev t W) = v 1 := (fin_ultra v).add_eq_left_of_lt h
  rw [map_one] at hh
  simp only [radical,ev,eval₂_add,eval₂_mul,eval₂_X,eval₂_ofNat,eval₂_one]
  exact hh

/-- One factor has absolute value at least that of the sum. Divide it
out of the product. This remains valid above two. -/
theorem select_finite {u y : K} {R : ℝ} (hu : 2*u ≠ 0) (hR : 0 ≤ R)
    (h : v (u^2-y^2) ≤ v (2*u)*R) :
    ∃ b : Bool, v (u-(if b then y else -y)) ≤ R := by
  have hu' : 0 < v (2*u) := FinitePlace.pos_iff.mpr hu
  have hsum : v (2*u) ≤ max (v (u+y)) (v (u-y)) := by
    rw [show 2*u=u+y+(u-y) by ring]
    exact fin_ultra v _ _
  rw [sq_sub_sq,map_mul] at h
  rcases le_max_iff.mp hsum with hs|hs
  · refine ⟨true,?_⟩
    simp only [if_true]
    exact le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right hs hR)) (hu'.trans_le hs)
  · refine ⟨false,?_⟩
    simp only [Bool.false_eq_true,if_false,sub_neg_eq_add]
    rw [mul_comm] at h
    exact le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right hs hR)) (hu'.trans_le hs)

variable {m : ℤ} {F A B : ℤ[X]} {r s : ℕ} {t c y z : K}
theorem c_unit (hc : c^2 = (m:K)) : v c ≤ 1 := by
  have h := fin_int v m
  rw [←hc,map_pow] at h
  nlinarith

theorem choose_radical (hm : F.coeff 0 = m) (hc : c^2 = (m:K)) (hc' : c ≠ 0)
    (hy : y^2 = ev (4*(m:K)*t) F) (ht : v t < 1) (s : ℕ) :
    ∃ b : Bool, v (c*ev t (radical F m s) - (if b then y else -y)) ≤ (v t)^s := by
  obtain ⟨J,hJ⟩ := ev_radical hm s hc hy
  have hunit := radical_unit v F m s ht
  have hne : ev t (radical F m s) ≠ 0 := FinitePlace.pos_iff.mp (by rw [hunit];norm_num)
  apply select_finite v (by exact mul_ne_zero (by norm_num) (mul_ne_zero hc' hne))
    (pow_nonneg (fpos v _) _)
  rw [hJ, ← mul_assoc 2 c, map_mul, map_mul, map_pow, map_pow, map_mul _ (2*c),hunit,mul_one]
  have h₂ : v (2*c) ≤ 1 := by
    rw [map_mul]
    exact mul_le_one₀ (by simpa using fin_int v 2) (fpos v c) (c_unit v hc)
  apply (mul_le_of_le_one_right
    (mul_nonneg (sq_nonneg _) (pow_nonneg (fpos v _) _)) (eval_unit v J ht.le)).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (fpos v _) _)
  rw [sq]
  exact mul_le_of_le_one_right (fpos v _) h₂


theorem candidate_small (p : Approx F A B m r s) (hm : F.coeff 0 = m)
    (hc : c^2 = (m:K)) (hc' : c ≠ 0) (hy : y^2 = ev (4*(m:K)*t) F) (ht : v t < 1) :
    ∃ b, v (candidate c y (4*(m:K)*t) A B b) ≤ v (4*(m:K))^r*(v t)^s := by
  obtain ⟨b,hb⟩ := choose_radical v hm hc hc' hy ht s
  obtain ⟨hU,hV,hD⟩ := ev_approx p t
  have he : candidate c y (4*(m:K)*t) A B b =
      (4*(m:K))^r * (c*(t^s*ev t p.D) +
      (c*ev t (radical F m s) - (if b then y else -y))*ev t p.V) := by
    change c * ev _ A - (if b then y else -y)*ev _ B = _
    rw [hU,hV,← hD]
    ring
  refine ⟨b,?_⟩
  rw [he,map_mul,map_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (fpos v _) _)
  apply fadd
  · rw [map_mul,map_mul,map_pow]
    apply (mul_le_of_le_one_left
      (mul_nonneg (pow_nonneg (fpos v _) _) (fpos v _)) (c_unit v hc)).trans
    exact mul_le_of_le_one_right (pow_nonneg (fpos v _) _) (eval_unit v _ ht.le)
  · rw [map_mul]
    exact (mul_le_of_le_one_right (fpos v _) (eval_unit v _ ht.le)).trans hb

theorem candidate_middle (p : Approx F A B m r s) (hc : c^2 = (m:K))
    (hy : y^2 = ev (4*(m:K)*t) F) (ht : 1 ≤ v t) (hz : v (4*(m:K)*t) ≤ 1) (b : Bool) :
    v (candidate c y (4*(m:K)*t) A B b) ≤ v (4*(m:K))^r*(v t)^r := by
  obtain ⟨hU,hV,_⟩ := ev_approx p t
  have hu := eval_unit v F hz
  rw [←hy,map_pow] at hu
  have hy' : v y ≤ 1 := by nlinarith
  change v (c*ev _ A - (if b then y else -y)*ev _ B) ≤ _
  rw [hU,hV]
  apply fsub
  · rw [map_mul,map_mul,map_pow]
    apply (mul_le_of_le_one_left (mul_nonneg (pow_nonneg (fpos v _) _) (fpos v _))
      (c_unit v hc)).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (fpos v _) _)
    simpa only [max_eq_left ht] using eval_finite v p.U t p.degU
  · rw [map_mul,fsign,map_mul,map_pow]
    apply (mul_le_of_le_one_left (mul_nonneg (pow_nonneg (fpos v _) _) (fpos v _)) hy').trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (fpos v _) _)
    simpa only [max_eq_left ht] using eval_finite v p.V t p.degV

/-- The improved estimate at a matching small place. -/
theorem finite_match {k : ℕ} (p : Approx F A B m r (r+k)) (hm : F.coeff 0 = m)
    (hc : c^2 = (m:K)) (hc' : c ≠ 0) (hy : y^2 = ev z F) (hz : v z ≤ 1) :
    ∃ b, v (candidate c y z A B b) * v (4*(m:K))^k ≤ v z ^ (r+k) := by
  have hq : 4*(m:K) ≠ 0 := by rw [← hc]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc')
  obtain ⟨t,rfl⟩ : ∃ t : K, z = 4*m*t := ⟨z/(4*m), (mul_div_cancel₀ z hq).symm⟩
  have hm' : ∃ b, v (candidate c y (4*(m:K)*t) A B b) ≤ v (4*(m:K))^r*(v t)^(r+k) := by
    rcases lt_or_ge (v t) 1 with ht|ht
    · exact candidate_small v p hm hc hc' hy ht
    · exact ⟨true, (candidate_middle v p hc hy ht hz true).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.le_add_right r k))
          (pow_nonneg (fpos v _) _))⟩
  obtain ⟨b,hb⟩ := hm'
  refine ⟨b,(mul_le_mul_of_nonneg_right hb (pow_nonneg (fpos v _) _)).trans_eq ?_⟩
  rw [map_mul v (4*(m:K)) t,mul_pow,pow_add (v (4*(m:K)))]
  ring

/-- The ordinary bound is uniform in the sign. -/
theorem finite_basic {d : ℕ} (hF : F.natDegree ≤ d) (hA : A.natDegree ≤ r)
    (hB : B.natDegree ≤ r) (hc : c^2 = (m:K)) (hy : y^2 = ev z F) (b : Bool) :
    v (candidate c y z A B b) ^2 ≤ (max (v z) 1)^(r*2+d) := by
  let T := max (v z) 1
  have ht : 1 ≤ T := le_max_right _ _
  have h₁ : v (c * ev z A)^2 ≤ T^(r*2+d) := by
    rw [map_mul,pow_add,pow_mul]
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ ht))
    exact pow_le_pow_left₀ (mul_nonneg (fpos v _) (fpos v _))
      ((mul_le_of_le_one_left (fpos v _) (c_unit v hc)).trans (eval_finite v A z hA)) _
  have h₂ : v ((if b then y else -y)*ev z B)^2 ≤ T^(r*2+d) := by
    rw [map_mul,fsign,mul_pow,← map_pow,hy,pow_add,pow_mul,mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (fpos v _) (eval_finite v B z hB) _)
      (eval_finite v F z hF) (fpos v _) (sq_nonneg _)
  have hs : v (candidate c y z A B b) ≤ max (v (c*ev z A)) (v ((if b then y else -y)*ev z B)) :=
    fsub v (le_max_left _ _) (le_max_right _ _)
  rcases le_max_iff.mp hs with hs|hs
  · exact (pow_le_pow_left₀ (fpos v _) hs _).trans h₁
  · exact (pow_le_pow_left₀ (fpos v _) hs _).trans h₂

end FirstPrimes.HeightGap
end
