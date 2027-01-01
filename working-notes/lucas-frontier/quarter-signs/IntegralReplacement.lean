import HeightCriterion

/- Integral replacement arithmetic. The digit decomposition and scaling
   follow openai/math a2bbc6fd, ABC.Effective.Rational.Replacement (Apache 2.0). -/
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Rational ABC.Rational.Probes NumberField Real MvPolynomial

variable {K : Type} [Field K]
variable {P : Param} (c : P.Code)

private lemma evalDigit {R : Type} [CommRing R] (y : P.Axis → R) (i : Fin 3) (x : Fin P.E) :
    value y ((digitForm c).g i x) = ∑ j, y (coord c i x j) * y none ^ j.val := by
  change value y (Digits.poly none (coord c i x)) = _
  simp only [value, Digits.poly, map_sum, map_mul, map_pow, eval₂Hom_X']

private def multiplier {R : Type} [CommRing R] (u : Fin 3 → R) : P.Axis → R
  | none => 1
  | some (i, x, _) => if x.val = 0 then u i else 1

private lemma scale {R : Type} [CommRing R] (y : P.Axis → R) (u : Fin 3 → R) (i : Fin 3) :
    value (fun j => multiplier u j * y j) ((digitForm c).a i) =
      u i * value y ((digitForm c).a i) := by
  have aux (x : Fin P.E) :
      value (fun j => multiplier u j * y j) ((digitForm c).g i x) =
        (if x.val = 0 then u i else 1) * value y ((digitForm c).g i x) := by
    simp only [evalDigit, coord, multiplier, one_mul, Finset.mul_sum, mul_assoc]
  simp only [Form.a, map_prod, map_pow, aux, mul_pow, Finset.prod_mul_distrib]
  refine congrArg (· * _) ?_
  let x₀ : Fin P.E := ⟨0, E_pos P⟩
  rw [Finset.prod_eq_single_of_mem x₀ (Finset.mem_univ _)]
  · rw [ite_eq_left (show x₀.val = 0 from rfl), show powIdx x₀ = 1 from rfl, pow_one]
  · intro x _ h
    rw [ite_eq_right (show x.val ≠ 0 from fun hx => h (Fin.ext hx)), one_pow]

private lemma eval_modulo {R : Type} [CommRing R] {m : R} {y z : P.Axis → R}
    (h : ∀ j, m ∣ z j - y j) (f : MvPolynomial P.Axis ℤ) :
    m ∣ value z f - value y f := by
  let φ := Ideal.Quotient.mk (Ideal.span {m})
  have hh : (fun i => φ (z i)) = fun i => φ (y i) :=
    funext fun j => Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h j))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  change φ _ = φ _
  rw [value, value, map_eval₂Hom, map_eval₂Hom, hh]

private lemma eval_bound {B : ℝ} (hB : 0 ≤ B) (v : InfinitePlace K)
    (y : P.Axis → 𝓞 K) (hy : ∀ j, v (y j : K) ≤ exp B) (i : Fin 3) :
    v (value y ((digitForm c).a i) : K) ≤ exp ((P.k:ℝ)^2 * (B+1)) := by
  let ι : 𝓞 K →+* K := algebraMap _ _
  have hg (x : Fin P.E) : v (ι (value y ((digitForm c).g i x))) ≤
      exp (((digitForm c).n i x : ℝ)*(B+1)) := by
    rw [evalDigit, map_sum]
    apply (v.val.sum_le _ _).trans
    let n := len c i x
    refine le_trans (b := ∑ _ : Fin n, exp (n*B)) (Finset.sum_le_sum fun j _ => ?_) ?_
    · simp only [map_mul, map_pow]
      refine (mul_le_mul (hy _) (pow_le_pow_left₀ (v.val.nonneg _) (hy none) _)
        (by positivity) (exp_pos _).le).trans ?_
      rw [← pow_succ', exp_nat_mul]
      exact pow_le_pow_right₀ (one_le_exp hB) j.isLt
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change _ ≤ exp (n * (B+1))
      rw [mul_add, mul_one, add_comm, exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp n]) (exp_pos _).le
  have hk : (digitForm c).k i ≤ (P.k : ℝ) ^ 2 := by
    exact_mod_cast ((digitForm c).k_le i).trans ((Nat.le_add_right _ 3).trans (K_rough c))
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ B+1)))
  change v (ι _) ≤ _
  simp only [Form.a, map_prod, map_pow, Form.k, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul,
    mul_assoc, exp_sum]
  refine Finset.prod_le_prod₀ (by intros; positivity) ?_
  intro x _
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (v.val.nonneg _) (hg x) _


/-- Round modulo the product D*M, and correct any vanished factors
    independently by changing only their constant terms. -/
private lemma avoid_zero (z : P.Axis → 𝓞 K) (N : 𝓞 K) (hn : N ≠ 0)
    {L : ℝ} (size : ∀ v : InfinitePlace K, v (N:K) ≤ exp L)
    (lift : ∀ t : 𝓞 K, ∃ u : 𝓞 K, N ∣ t-u ∧ ∀ v : InfinitePlace K, v (u:K) ≤ exp L) :
    ∃ y : P.Axis → 𝓞 K, (∀ j, N ∣ z j - y j) ∧
      (∀ i, value y ((digitForm c).a i) ≠ 0) ∧
      ∀ (v : InfinitePlace K) j, v (y j:K) ≤ exp (L+1) := by
  classical
  choose b modb small using fun j => lift (z j)
  let t (i : Fin 3) (x : Fin P.E) := if value b ((digitForm c).g i x) = 0 then N else 0
  let d : P.Axis → 𝓞 K
    | none => 0
    | some (i,x,j) => if j.val = 0 then t i x else 0
  let y := fun j => b j + d j
  have casesD (j) : d j = N ∨ d j = 0 := by
    rcases j with _ | ⟨i,x,j⟩
    · exact .inr rfl
    simp only [d, t]
    split_ifs <;> simp
  refine ⟨y, fun j => ?_, fun i => ?_, fun v j => ?_⟩
  · rw [show z j - y j = (z j - b j) - d j by unfold y; ring]
    exact dvd_sub (modb j) (by rcases casesD j with h|h <;> simp [h])
  · simp only [Form.a, map_prod, map_pow]
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    apply pow_ne_zero
    have inc : value y ((digitForm c).g i x) = value b ((digitForm c).g i x) + t i x := by
      rw [evalDigit, evalDigit]
      simp only [y, show d none = 0 from rfl, add_zero, add_mul, Finset.sum_add_distrib]
      congr 1
      let j₀ : Fin (len c i x) := ⟨0, Nat.succ_pos _⟩
      rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
      · change t i x * b none ^ 0 = t i x
        rw [pow_zero, mul_one]
      · intro j _ hj
        have h : j.val ≠ 0 := fun hh => hj (Fin.ext hh)
        change (if j.val = 0 then t i x else 0) * _ = _
        rw [ite_eq_right h, zero_mul]
    rw [inc]
    unfold t
    split <;> simp_all only [add_zero, zero_add] <;> assumption
  · change v ((↑(b j + d j)) : K) ≤ _
    have h : v (d j:K) ≤ exp L := by
      rcases casesD j with h|h
      · rw [h]; exact size v
      · simp [h, (exp_pos L).le]
    push_cast
    refine (map_add_le_add v.val _ _).trans ((add_le_add (small j v) h).trans ?_)
    rw [exp_add]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos L).le]


private lemma correct {a A : Fin 3 → 𝓞 K} {m : 𝓞 K} {L H : ℝ}
    (add : a 0 + a 1 = a 2) (cop : IsCoprime (a 0) (a 1))
    (lift : ∀ t : 𝓞 K, ∃ u : 𝓞 K, m ∣ t-u ∧ ∀ v : InfinitePlace K, v (u:K) ≤ exp L)
    (con : ∀ i, m ∣ a i - A i)
    (bd : ∀ (v : InfinitePlace K) i, v (A i:K) ≤ exp H) :
    ∃ u : Fin 3 → 𝓞 K, u 0 * A 0 + u 1 * A 1 = u 2 * A 2 ∧
      (∀ i, m ∣ 1-u i) ∧ ∀ (v : InfinitePlace K) i, v (u i:K) ≤ 5*exp L*exp H := by
  obtain ⟨r,s,rs⟩ := cop
  obtain ⟨x,hx,bx⟩ := lift r
  obtain ⟨y,hy,by'⟩ := lift s
  let w : Fin 3 → 𝓞 K := ![x,y,0]
  let u := fun i => x*A 0 + y*A 1 - w i * (A 0 + A 1 - A 2)
  refine ⟨u, ?_, ?_, ?_⟩
  · simp only [u, show w 0 = x from rfl, show w 1 = y from rfl, show w 2 = 0 from rfl]
    ring
  · intro i
    let φ := Ideal.Quotient.mk (Ideal.span {m})
    have comm (j) : φ (a j) = φ (A j) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (con j))
    have h1 : φ r = φ x := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hx)
    have h2 : φ s = φ y := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hy)
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    change φ 1 = φ (u i)
    simp only [u, map_sub, map_mul, map_add, ← comm, ← h1, ← h2, ← add,
      sub_self, mul_zero, sub_zero]
    rw [← map_mul, ← map_mul, ← map_add, rs]
  · intro v i
    have bw : v (w i:K) ≤ exp L := by
      fin_cases i
      · exact bx v
      · exact by' v
      · change v ((0:𝓞 K):K) ≤ exp L
        simp [(exp_pos L).le]
    change v ((↑(x*A 0 + y*A 1 - w i * (A 0 + A 1 - A 2))) : K) ≤ _
    push_cast
    have h1 := (map_sub_le_add v.val ((A 0:K) + A 1) (A 2:K)).trans
      (add_le_add ((map_add_le_add v.val _ _).trans (add_le_add (bd v 0) (bd v 1))) (bd v 2))
    apply (map_sub_le_add v.val _ _).trans
    apply le_trans (add_le_add (map_add_le_add v.val _ _) le_rfl)
    simp only [map_mul]
    refine le_trans (add_le_add (add_le_add
      (mul_le_mul (bx v) (bd v 0) (v.val.nonneg _) (exp_pos _).le)
      (mul_le_mul (by' v) (bd v 1) (v.val.nonneg _) (exp_pos _).le))
      (mul_le_mul bw h1 (v.val.nonneg _) (exp_pos _).le)) ?_
    exact le_of_eq (by ring)


private lemma slack {k L : ℝ} (hk : 10 ≤ k) (hL : 0 ≤ L) :
    5 * exp L * exp (k^2 * (L+2)) * exp (L+1) ≤ exp (k^3 * (L+3)) := by
  have kv : 1 ≤ k^2 := one_le_pow₀ (by linarith)
  have u : 10*k^2 ≤ k^3 := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right u hL
  have hv := mul_le_mul_of_nonneg_right kv hL
  have five : 5 ≤ exp 4 := by linarith only [add_one_le_exp 4]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right five (exp_pos L).le) (exp_pos _).le) (exp_pos _).le) ?_
  rw [← exp_add, ← exp_add, ← exp_add]
  exact exp_le_exp.mpr (by linarith only [hm,hv,u,kv,hL])

set_option maxHeartbeats 900000 in
/-- A replacement for the actual digit polynomials over the ring of integers.
    The clearing factor D may be divisible by primes in the modulus M. -/
theorem integralReplacement [NumberField K] (z : P.Axis → 𝓞 K) (a : Fin 3 → 𝓞 K)
    {D M : ℕ} (hd : 0 < D) (hm : 1 < M) (add : a 0 + a 1 = a 2)
    (cop : IsCoprime (a 0) (a 1))
    (entry : ∀ i, value z ((digitForm c).a i) = (D:𝓞 K) * a i)
    {L : ℝ} (hL : 0 ≤ L) (hN : (D:ℝ)*M ≤ exp L)
    (lift : ∀ t : 𝓞 K, ∃ u : 𝓞 K, (D:𝓞 K)*M ∣ t-u ∧ ∀ v : InfinitePlace K, v (u:K) ≤ exp L) :
    ∃ y : P.Axis → 𝓞 K,
      value y ((digitForm c).a 0) + value y ((digitForm c).a 1) = value y ((digitForm c).a 2) ∧
      (∀ i, value y ((digitForm c).a i) ≠ 0) ∧ (∀ j, (M:𝓞 K) ∣ z j - y j) ∧
      ∀ (v : InfinitePlace K) j, v (y j:K) ≤ exp ((P.k:ℝ)^3 * (L+3)) := by
  have nonunit : ¬ (M:𝓞 K) ∣ 1 := by
    intro h
    have e := (isUnit_iff_dvd_one.mpr h).map (Algebra.norm ℤ)
    rw [Algebra.norm_natCast, isUnit_pow_iff Module.finrank_pos.ne', Int.isUnit_iff] at e
    omega
  have nn : (D:𝓞 K)*M ≠ 0 := by exact_mod_cast Nat.mul_ne_zero hd.ne' (by omega : M ≠ 0)
  have ns (v : InfinitePlace K) : v (((D:𝓞 K)*M:𝓞 K):K) ≤ exp L := by
    push_cast
    simpa only [map_mul, InfinitePlace.map_natCast] using hN
  obtain ⟨y, modY, yn, ys⟩ := avoid_zero c z _ nn ns lift
  have quot (i) : ∃ b : 𝓞 K, value y ((digitForm c).a i) = D * b ∧ (M:𝓞 K) ∣ a i - b := by
    have h := eval_modulo modY ((digitForm c).a i)
    rw [entry] at h
    obtain ⟨u, hu⟩ := h
    exact ⟨a i - M * u, by linear_combination -hu, u, by ring⟩
  choose A ha hac using quot
  have small (v : InfinitePlace K) (i) : v (A i:K) ≤ exp ((P.k:ℝ)^2*(L+2)) := by
    have h := eval_bound c (by positivity : 0 ≤ L+1) v y (ys v) i
    rw [ha, show L+1+1=L+2 by ring] at h
    push_cast at h
    rw [map_mul, InfinitePlace.map_natCast] at h
    exact (le_mul_of_one_le_left (v.val.nonneg _) (Nat.one_le_cast.mpr hd)).trans h
  have modM {t : 𝓞 K} (h : (D:𝓞 K)*M ∣ t) := dvd_trans (dvd_mul_left (M:𝓞 K) (D:𝓞 K)) h
  obtain ⟨u, sum, congr, su⟩ := correct add cop (fun t => by
    obtain ⟨w,r,b⟩ := lift t
    exact ⟨w,modM r,b⟩) hac small
  have bound (j : P.Axis) :
      (M:𝓞 K) ∣ 1 - multiplier u j ∧ ∀ v : InfinitePlace K,
        v ((multiplier u j : 𝓞 K):K) ≤ 5*exp L * exp ((P.k:ℝ)^2 * (L+2)) := by
    have casesM : multiplier u j = 1 ∨ ∃ i, multiplier u j = u i := by
      rcases j with _ | ⟨i,x,t⟩
      · exact .inl rfl
      rw [multiplier]
      split
      · exact .inr ⟨i, rfl⟩
      · exact .inl rfl
    rcases casesM with e | ⟨i,e⟩
    · rw [e, sub_self]
      refine ⟨dvd_zero _, fun v => ?_⟩
      push_cast
      rw [map_one]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp hL)) (one_le_exp (by positivity))
    · rw [e]; exact ⟨congr i,fun v => su v i⟩
  refine ⟨fun j => multiplier u j * y j, ?_, ?_, ?_, ?_⟩
  · simp only [scale, ha]
    linear_combination (D:𝓞 K)*sum
  · intro i
    rw [scale]
    apply mul_ne_zero _ (yn i)
    intro h
    exact nonunit (by simpa only [h,sub_zero] using congr i)
  · intro j
    rw [show z j - multiplier u j * y j =
      (z j - y j) + (1 - multiplier u j)*y j by ring]
    exact dvd_add (modM (modY j)) (dvd_mul_of_dvd_left (bound j).1 _)
  · intro v j
    push_cast
    rw [map_mul]
    exact (mul_le_mul ((bound j).2 v) (ys v j) (v.val.nonneg _) (by positivity)).trans
      (slack (ten_le_k P) hL)

#print axioms integralReplacement

end OAI.NumberTheory.Lucas
