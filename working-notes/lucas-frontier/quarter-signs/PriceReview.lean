import AboveThirty

/- Scale choice adapted from ExplicitScale.lean and the OpenAI effective ABC
   parameter construction at a2bbc6fd (Apache 2.0). The Lucas application
   adapts EffectiveGranville, HeightWindow, ExceptionWindow, AboveThirty. -/
noncomputable section
namespace Granville.PriceReview
open Real NumberField LucasContact BoxSplit LayerPrimitive ExceptionAudit LucasTwist
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC.Rational

def leastS : ℕ := ⌈exp 4000⌉₊
def leastDigits (s : ℕ) : ℕ := 2^⌈(s:ℝ)^300 / log 2⌉₊
def base := leastDigits leastS

private theorem leastLog (s : ℕ) : (s:ℝ)^300 ≤ log (leastDigits s) := by
  rw [leastDigits, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp (Nat.le_ceil _)

private theorem leastLarge : 10^12 ≤ (leastS:ℝ) := by
  have h : (10:ℝ)^12 ≤ exp 4000 := by
    rw [← log_le_iff_le_exp (by norm_num), log_pow, Nat.cast_ofNat]
    linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 10)]
  exact h.trans (Nat.le_ceil _)

/-- Every Setup in HeightCriterion already requires these lower bounds,
    independently of the final radical comparison. -/
theorem unavoidable (p : Setup) :
    leastS ≤ p.s ∧ base ≤ p.k ∧ 1000*(base:ℝ)^10000 ≤ log p.H := by
  have h : 4000 ≤ log (p.s:ℝ) := by
    have t := mul_le_mul_of_nonneg_right p.small (log_nonneg p.one_le_s)
    linarith only [t,p.big]
  have hs : leastS ≤ p.s := Nat.ceil_le.mpr ((le_log_iff_exp_le p.s_pos).mp h)
  have hk : base ≤ p.k := by
    obtain ⟨l,e⟩ := p.k_pow
    have he := (le_log_iff_exp_le p.k_pos).mpr p.k_lo
    rw [e,Nat.cast_pow,Nat.cast_ofNat,log_pow] at he
    rw [base,leastDigits,e]
    apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hs) 300).trans he
  exact ⟨hs,hk,(mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hk) 10000)
    (by norm_num : (0:ℝ) ≤ 1000)).trans (setup_floor p)⟩

#print axioms unavoidable

set_option exponentiation.threshold 6000 in
/-- The old digit parameter dominates this power of the new one. -/
theorem saving : base^(2^8700:ℕ) ≤ digits (2^5800) := by
  have hs : leastS ≤ 2^5771 := by
    apply Nat.ceil_le.mpr
    rw [← le_log_iff_exp_le (by positivity), Nat.cast_pow,Nat.cast_ofNat,log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9]
  have hb : ⌈(leastS:ℝ)^300 / log 2⌉₊ ≤ 2*leastS^300 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) leastS) 300),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) leastS) 300]
  rw [base,leastDigits,← pow_mul,digits]
  apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
  refine le_trans (Nat.mul_le_mul_right (2^8700) (hb.trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs 300)))) ?_
  rw [mul_assoc, ← pow_mul, ← pow_add, ← pow_mul]

#print axioms saving

private lemma degree {s : ℕ} (k : ℕ) {H : ℝ}
    (hs : 2 ≤ (s : ℝ)) (h : (s : ℝ) ^ 4 ≤ H) :
    ∃ q T : ℕ, H ^ 3 ≤ q ∧ (q : ℝ) ≤ H ^ 4 ∧
      (T : ℝ) = 1 / (s : ℝ) ^ 3 * (k : ℝ) ^ 6 * q := by
  let n := ⌈H ^ 3⌉₊
  have s1 : 1 ≤ (s : ℝ) := by linarith only [hs]
  have H1 : 1 ≤ H := (one_le_pow₀ s1).trans h
  have H3 := one_le_pow₀ (n := 3) H1
  have hn : (n : ℝ) ≤ 2 * H ^ 3 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans H3)).le.trans (by linarith only [H3])
  refine ⟨s ^ 3 * n, k ^ 6 * n, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ s1))
  · rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (s : ℝ) ^ 3 * (s * H ^ 3) :=
        mul_le_mul_of_nonneg_left
          (hn.trans (mul_le_mul_of_nonneg_right hs (zero_le_one.trans H3)))
          (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← pow_succ, pow_succ' H 3]
        exact mul_le_mul_of_nonneg_right h (zero_le_one.trans H3)
  · have : (s : ℝ) ≠ 0 := (zero_lt_one.trans_le s1).ne'
    push_cast
    field_simp


private theorem mkScale {s : ℕ} {ε H : ℝ} (hs : 10^10 ≤ (s : ℝ))
    (pos : 0 < ε) (small : ε ≤ 1/100) (big : 40 ≤ ε * log s)
    (hp : 0 < H) (bound : 1000 * (leastDigits s : ℝ)^10000 ≤ log H) :
    ∃ p : Setup, p.H = H ∧ p.s = s ∧ p.k = leastDigits s ∧ p.eps = ε := by
  let k := leastDigits s
  have hk : exp ((s : ℝ)^300) ≤ k := by
    exact (le_log_iff_exp_le (show (0:ℝ) < k by unfold k leastDigits; positivity)).mp (leastLog s)
  have he (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have hs' : 1 ≤ (s : ℝ) := by linarith only [hs]
  have s4 : (s : ℝ) ^ 4 ≤ k :=
    (pow_le_pow_right₀ hs' (by decide : 4 ≤ 300)).trans ((he _).trans hk)
  have k1 : 1 ≤ (k : ℝ) := (one_le_pow₀ hs').trans s4
  let X := exp (log H / 1000)
  have hX : exp ((k : ℝ)^10000) ≤ X :=
    exp_le_exp.mpr ((le_div_iff₀ (by norm_num : (0:ℝ)<1000)).mpr (by rw [mul_comm]; exact bound))
  have hH : H = X ^ 1000 := by
    unfold X
    rw [← exp_nat_mul, Nat.cast_ofNat,
      show (1000 : ℝ) * (log H / 1000) = log H by ring, exp_log hp]
  have kX : (k : ℝ) ≤ X :=
    (le_self_pow₀ k1 (by decide : 10000 ≠ 0)).trans ((he _).trans hX)
  have XH : X ≤ H := hH.symm ▸ le_self_pow₀ (k1.trans kX) (by decide)
  obtain ⟨q, T, qlo, qhi, teq⟩ :=
    degree k (by linarith only [hs]) (s4.trans (kX.trans XH))
  exact ⟨⟨⟨s, k, H, X, q, T, hs, ⟨_, rfl⟩, hk, hX, hH, qlo, qhi, teq⟩,
    ε, pos, small, big⟩, rfl, rfl, rfl, rfl⟩

/-- Exact minimum log height for existence of a Setup.
    Constructing arithmetic data is separate. -/
theorem setup_iff {H : ℝ} (h : 0 < H) :
    (∃ p : Setup, p.H = H) ↔ 1000*(base:ℝ)^10000 ≤ log H := by
  constructor
  · rintro ⟨p,rfl⟩
    exact (unavoidable p).2.2
  · intro bound
    have hs : 10^10 ≤ (leastS:ℝ) := (by norm_num : (10:ℝ)^10 ≤ 10^12).trans leastLarge
    have big : 40 ≤ (1/100:ℝ) * log (leastS:ℝ) := by
      have hl : 4000 ≤ log (leastS:ℝ) :=
        (le_log_iff_exp_le (by linarith only [hs] : 0 < (leastS:ℝ))).mpr (Nat.le_ceil _)
      linarith only [hl]
    obtain ⟨p,e,_⟩ := mkScale hs (by norm_num) le_rfl big h bound
    exact ⟨p,e⟩

#print axioms setup_iff

variable {K : Type} [Field K] [NumberField K]

/-- For the actual projective radical. All unproved construction
    obligations appear in the final argument, build. -/
private theorem smallHeight {s : ℕ} {ε H : ℝ} (hs : 10^10 ≤ (s : ℝ))
    (pos : 0 < ε) (small : ε ≤ 1/100) (big : 40 ≤ ε * log s)
    (hp : 0 < H) (bound : 1000 * (leastDigits s : ℝ)^10000 ≤ log H)
    (a : Fin 3 → K) (ha : a 0 + a 1 = a 2) (nz : ∀ i, a i ≠ 0)
    (balanced : ∀ v : InfinitePlace K, max (v (a 0)) (v (a 1)) = exp H)
    (build : ∀ p : Setup, p.H = H → p.s = s → p.k = leastDigits s → p.eps = ε →
      ∃ c : p.par.Code, Nonempty (Inputs p c a (localRad a))) :
    (0.982 - 18*ε) * H < radical a := by
  obtain ⟨p,h,l,k,e⟩ := mkScale hs pos small big hp bound
  obtain ⟨c,⟨w⟩⟩ := build p h l k e
  rw [← e, ← h]
  exact heightCriterion p c a ha (by rw [h]; exact balanced) _
    ⟨localRad_fin nz, (radical_eq_mean a).symm⟩ (localRad_inf a) w

private def FlexibleTarget : Prop :=
  ∀ (P Q : ℤ), Admissible P Q → ∀ m k : ℕ, 0 < m → 0 < k →
    ∀ (F : Type) [Field F] [NumberField F] (a : FieldData P Q m F),
    ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:F) a.z m)) →
    ∀ p : Setup, p.H = k * ht a.g → p.eps = 1/100 →
      room p.k (Module.finrank ℚ F) (ht a.g) p.H →
      Nonempty (a.LocalFactors p k)

set_option maxHeartbeats 2000000 in
private theorem flexible : FlexibleTarget := by
  classical
  intro P Q hp m k hm hk K iK nK a span p hh heps hr
  obtain ⟨b,coe,add,cop⟩ := a.integral_twist hp hm k
  have an (i) : (b i:K) ≠ 0 := by rw [coe]; exact (a.twisted_facts hp hm hk).1 i
  have nz (i) : b i ≠ 0 := by
    intro h
    apply an i
    simp [h]
  have size (i) (v : InfinitePlace K) : log (v (b i:K)) ≤ p.H+1 := by
    apply (log_le_iff_le_exp (show 0 < v (b i:K) from v.val.pos (an i))).mpr
    have mx := a.twisted_balance (k := k) hp hm v
    rw [← hh, ← coe 0, ← coe 1] at mx
    have u := (le_max_left _ _).trans_eq mx
    have w := (le_max_right _ _).trans_eq mx
    have up : exp p.H ≤ exp (p.H+1) := exp_le_exp.mpr (by linarith)
    fin_cases i
    · exact u.trans up
    · exact w.trans up
    · change v (b 2:K) ≤ _
      rw [← add, RingOfIntegers.coe_eq_algebraMap, map_add, exp_add]
      apply (v.val.add_le _ _).trans
      apply (add_le_add u w).trans
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left (by linarith only [exp_one_gt_d9]) (exp_pos _).le
  have hE : 300 ≤ p.par.E := by
    change 300 ≤ ⌈3/p.eps⌉₊
    rw [heps]
    exact Nat.cast_le (α := ℝ) |>.mp (le_trans (by norm_num) (Nat.le_ceil _))
  let x : Fin p.par.E := ⟨299, hE⟩
  obtain ⟨I,hi,eq,mass⟩ := groupedIdeals b nz add cop hE
  choose B L pos bound total rows cols cap high using
    fun i => archProfile (b i) (an i) (size i) (I i) (hi i) (eq i) x
  let d : ℝ := Module.finrank ℚ K
  let F := 1 + ht a.g + log d
  have hd : 1 ≤ d := by unfold d; exact_mod_cast Module.finrank_pos
  have hf : 1 ≤ F := by unfold F; linarith only [a.hsmall,log_nonneg hd]
  obtain ⟨D,f,dp,ds,mem,id,fit⟩ := joinFactors b an I hi eq L rows cols hf
    (discr_tight a hp hm span) (by omega)
  refine ⟨⟨D,dp,100*(p.par.E:ℝ)^2*d*F,ds,(lucasBoxes a hp hm span p hr).1,
    B,pos,bound,total,f,?_,?_,x,le_rfl,?_,?_⟩⟩
  · intro i
    rw [id,coe]
  · intro i j v
    exact (fit i j v).trans (exp_le_exp.mpr (add_le_add_left (cap i j v) _))
  · intro v i
    apply (fit i x v).trans
    rw [high,coe, exp_le_exp]
    change B i x - _ + 100*(p.par.E:ℝ)^2*d*F ≤ _
    exact (sub_add_eq_add_sub _ _ _).le
  · rw [← (show (fun i => (b i:K)) = a.twisted k from funext coe)]
    exact mass f mem

variable {F : Type} [Field F] [NumberField F] {P Q : ℤ}
    {n m k : ℕ} {L : List ℕ}

/- Pointwise criterion with no index cutoff. It needs the original
    height and room bounds, and just one combined bound for the old mass. -/
set_option maxHeartbeats 1700000 in
theorem lowerHeight
    (a : FieldData P Q m F) (hp : Admissible P Q) (hn : 3 < n) (s : Parts n m k L)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:F) a.z m)))
    (height : 1000 * (base:ℝ)^10000 ≤ log (k * ht a.g))
    (budget : room (base) (Module.finrank ℚ F) (ht a.g) (k * ht a.g))
    (loss : ((((L.map (fun p => k/p)).sum : ℕ):ℝ) + 6) * ht a.g +
        2*log (2*n:ℝ) + (L.length+3:ℝ) * log 2 ≤ 0.604 * (k * ht a.g)) :
    NewPrime P Q n := by
  have hs : 10^10 ≤ (leastS:ℝ) := (by norm_num : (10:ℝ)^10 ≤ 10^12).trans leastLarge
  have big : 40 ≤ (1/100:ℝ) * log (leastS:ℝ) := by
    have h : 4000 ≤ log (leastS:ℝ) :=
      (le_log_iff_exp_le (by linarith only [hs] : 0 < (leastS:ℝ))).mpr (Nat.le_ceil _)
    linarith only [h]
  have hk : (0:ℝ) < k := by exact_mod_cast s.posK
  have pos : 0 < ht a.g := by linarith only [a.hsmall]
  obtain ⟨nz, rad⟩ := a.twisted_facts hp s.posM s.posK
  have add : a.twisted k 0 + a.twisted k 1 = a.twisted k 2 := by
    exact (sub_eq_add_neg _ _).symm
  have low := smallHeight hs (by norm_num) le_rfl big (mul_pos hk pos) height
    (a.twisted k) add nz (a.twisted_balance hp s.posM) (by
      intro p h l b e
      have hr : room p.k (Module.finrank ℚ F) (ht a.g) p.H := by
        rw [b,h]
        exact budget
      obtain ⟨f⟩ := flexible P Q hp m k s.posM s.posK F a span p h e hr
      obtain ⟨u,v⟩ := a.weights hr f
      exact a.of_weights hp s.posM span s.posK u (a.routesOfCheap hp s.posM span hr u v))
  apply new_prime hn
  by_contra bad
  rw [rad] at low
  have raw := a.raw_rad hp s bad
  linarith only [raw, low, loss]

variable {b : ℕ}

private theorem digitsLarge : 10^12 ≤ log (base:ℝ) := by
  have h : 1 ≤ (leastS:ℝ) := by linarith only [leastLarge]
  exact (leastLarge.trans (le_self_pow₀ h (by decide : 300 ≠ 0))).trans (leastLog leastS)

private theorem windowLogs (hb : 10^12 ≤ log b) (low : lowerIndex b ≤ n) :
    (10:ℝ) ≤ b ∧ 75 * (b:ℝ)^100 ≤ log n ∧
    10^12 ≤ log n ∧ 10^11 ≤ log (log n) := by
  have p := log_le_log (show (0:ℝ) < lowerIndex b by unfold lowerIndex; positivity)
    (Nat.cast_le.mpr low)
  rw [lowerIndex, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow] at p
  have slack : 75 * (b:ℝ)^100 ≤ log n := by
    linarith only [p, mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 100), pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 100]
  have h := hb.trans (log_le_self (Nat.cast_nonneg _))
  have h1 : (1:ℝ) ≤ b := by linarith only [h]
  have bn : (b:ℝ) ≤ log n := by
    linarith only [slack, le_self_pow₀ h1 (by decide : 100 ≠ 0), h1]
  exact ⟨by linarith only [h], slack, h.trans bn, (by norm_num : (10:ℝ)^11 ≤ 10^12).trans
    (hb.trans (log_le_log (zero_lt_one.trans_le h1) bn))⟩

private theorem above (hb : (10:ℝ) ≤ b) (hn : upperIndex b ≤ n) :
    heightCap b n ≤ 1/3 := by
  have p := log_le_log (show (0:ℝ) < upperIndex b by unfold upperIndex; positivity)
    (Nat.cast_le.mpr hn)
  rw [upperIndex, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow] at p
  have h1 : (1:ℝ) ≤ b := by linarith
  have big : 100 ≤ (b:ℝ)^10000 :=
    (show (100:ℝ) ≤ 10^2 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) hb 2).trans (pow_le_pow_right₀ h1 (by decide)))
  rw [heightCap, ← le_log_iff_exp_le (by norm_num), log_div (by norm_num) (by norm_num), log_one]
  linarith only [p,big, mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 10000), log_le_self (by norm_num : (0:ℝ) ≤ 3)]

private theorem indices (hb : 10 ≤ (b:ℝ)) : lowerIndex b ≤ upperIndex b := by
  apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
  have h1 : 1 ≤ b := Nat.one_le_cast.mp (show (1:ℝ) ≤ b by linarith only [hb])
  exact Nat.mul_le_mul (by decide) (pow_le_pow_right₀ h1 (by decide))

set_option maxHeartbeats 1400000 in
theorem exceptionWindow (hp : Admissible P Q) (eb : b = base)
    (low : lowerIndex b ≤ n) (bad : ¬NewPrime P Q n) :
    n < upperIndex b ∧ |(P:ℝ)| ≤ 2*exp (heightCap b n) ∧
    |(Q:ℝ)| ≤ exp (heightCap b n) ^ 2 := by
  have hb : 10^12 ≤ log b := eb.symm ▸ digitsLarge
  obtain ⟨ten,slack,ln,lln⟩ := windowLogs hb low
  obtain ⟨n3,m,k,L,w,sm,_,old,cost⟩ := peel_at_logs ln lln
  obtain ⟨K,i,j,a,span⟩ := with_span P Q hp m w.posM
  have budget := field_budget_log ten slack w.eq w.posM w.posK sm
    (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
    (show (Module.finrank ℚ K:ℝ) ≤ 2*m by exact_mod_cast a.degree) a.hsmall
  have kp : (0:ℝ) < k := by exact_mod_cast w.posK
  have mp : (0:ℝ) < m := by exact_mod_cast w.posM
  have ph : 0 < ht a.g := by linarith only [a.hsmall]
  have height : ht a.g < heightCap b n := by
    by_contra! big
    rw [heightCap, ← le_log_iff_exp_le ph] at big
    have eq : log n = log m + log k := by rw [w.eq, Nat.cast_mul, log_mul mp.ne' kp.ne']
    apply bad
    apply lowerHeight a hp n3 w span
    · rw [← eb,log_mul kp.ne' ph.ne']
      linarith only [big,eq,sm]
    · rw [← eb]
      exact budget
    · linarith only [cost, mul_le_mul_of_nonneg_right old ph.le,
        mul_le_mul_of_nonneg_left a.hsmall kp.le, mul_pos kp ph]
  have h := exp_le_exp.mpr height.le
  exact ⟨lt_of_not_ge fun high => height.not_ge ((above ten high).trans a.hsmall),
    (a.coeff hp).1.trans (mul_le_mul_of_nonneg_left h (by norm_num)),
    (a.coeff hp).2.trans (pow_le_pow_left₀ (exp_pos _).le h 2)⟩

theorem sharpTail (P Q : ℤ) (hp : Admissible P Q) (n : ℕ)
    (high : upperIndex (base) ≤ n) : NewPrime P Q n := by
  have big := digitsLarge.trans (log_le_self (Nat.cast_nonneg _))
  have ten := (show (10:ℝ) ≤ 10^12 by norm_num).trans big
  by_contra bad
  exact (exceptionWindow hp rfl ((indices ten).trans high) bad).1.not_ge high

#print axioms exceptionWindow
#print axioms sharpTail
theorem oddTail (P Q : ℤ) (hp : Admissible P Q) (n : ℕ)
    (hn : upperIndex (base) ≤ n) : HasWitness P Q n :=
  newOdd (sharpTail P Q hp n hn)

private lemma exactOdd {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 30 < n) :
    HasWitness P Q n ↔ ¬ Obstruction n (last P Q n) := by
  have cp : LucasDiscriminant.Coprime P Q := by
    intro p pr h k
    have z : _root_.Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr
      (by rw [Int.natAbs_natCast]; exact Nat.prime_def.mpr pr)
    exact z.not_isUnit (hp.2.2.1.isUnit_of_dvd' h k)
  exact (exact_tests cp (by omega : 12 < n) (hp.2.2.2.2 n (by omega))).1

/-- No height conjecture or construction hypothesis appears on either side. -/
theorem aboveThirty_iff :
    (∀ P Q : ℤ, Admissible P Q → ∀ n : ℕ, 30 < n → HasWitness P Q n) ↔
      Remaining (base) := by
  constructor
  · intro h n hn _ _ P Q hp _
    exact (exactOdd hp hn).mp (h P Q hp n hn)
  · intro tests P Q hp n hn
    by_contra bad
    obtain ⟨A,B,l,ab,small,_,_,fail⟩ := descendFailure hp hn bad
    have below := lt_of_not_ge (mt (oddTail A B ab l) fail)
    apply fail
    apply (exactOdd ab small.1).mpr
    apply tests l small.1 below (minimal_shape small) A B ab
    intro low
    exact (exceptionWindow ab rfl low (mt newOdd fail)).2

#print axioms oddTail
#print axioms aboveThirty_iff
end Granville.PriceReview
