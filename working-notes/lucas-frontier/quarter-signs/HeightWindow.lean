import TargetFactors

noncomputable section
namespace Granville
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded

/-- Any admissible setup already enforces the lower log height threshold. -/
theorem setup_floor (p : Setup) : 1000 * (p.k:ℝ)^10000 ≤ log p.H := by
  have bound := log_le_log (exp_pos _) p.X_lo
  rw [log_exp] at bound
  rw [p.H_eq, log_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)

/-- The proved field budget cannot be met at a small k by increasing
    the characteristic root height. This is a restriction of the budget. -/
theorem room_floor {b : ℕ} {d h k : ℝ} (hh : 0 < h) (large : 1 ≤ k*h)
    (hr : room b d h (k*h)) :
    (b:ℝ)^1000 * (2*d)^100 * ((2:ℝ)^(b^100))^100 < k := by
  unfold room at hr
  have c : h ≤ 1 + h + log (k*h) := by linarith only [log_nonneg large]
  have cmp := mul_le_mul_of_nonneg_left c
    (by positivity : 0 ≤ (b:ℝ)^1000 * (2*d)^100)
  have u := (lt_div_iff₀ (by positivity)).mp (cmp.trans_lt hr)
  rw [mul_right_comm] at u
  exact lt_of_mul_lt_mul_right u hh.le

variable {F : Type} [Field F] [NumberField F] {P Q : ℤ}
    {n m k : ℕ} {L : List ℕ}

/-- Pointwise criterion with no index cutoff. It needs the original
    height and room bounds, and just one combined bound for the old mass. -/
theorem effectiveAtHeight (build : TargetConstruction)
    (a : FieldData P Q m F) (hp : Admissible P Q) (hn : 3 < n) (s : Parts n m k L)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:F) a.z m)))
    (height : 1000 * (digits (2^5800):ℝ)^10000 ≤ log (k * ht a.g))
    (budget : room (digits (2^5800)) (Module.finrank ℚ F) (ht a.g) (k * ht a.g))
    (loss : ((((L.map (fun p => k/p)).sum : ℕ):ℝ) + 6) * ht a.g +
        2*log (2*n:ℝ) + (L.length+3:ℝ) * log 2 ≤ 0.604 * (k * ht a.g)) :
    NewPrime P Q n := by
  have hs : 10^10 ≤ ((2^5800 : ℕ) : ℝ) := by
    exact_mod_cast (by decide : 10^10 ≤ 2^34).trans
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by decide : 34 ≤ 5800))
  have big : 40 ≤ (1/100:ℝ) * log ((2^5800 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9]
  have hk : (0:ℝ) < k := by exact_mod_cast s.posK
  have pos : 0 < ht a.g := by linarith only [a.hsmall]
  obtain ⟨nz, rad⟩ := a.twisted_facts hp s.posM s.posK
  have add : a.twisted k 0 + a.twisted k 1 = a.twisted k 2 := by
    exact (sub_eq_add_neg _ _).symm
  have low := explicitHeight hs (by norm_num) le_rfl big (mul_pos hk pos) height
    (a.twisted k) add nz (a.twisted_balance hp s.posM) (by
      intro p h l b e
      apply atScale_of_prices (prices_of_target build) P Q hp m k s.posM s.posK F a span p h l b e
      rw [b, h]
      exact budget)
  apply new_prime hn
  by_contra bad
  rw [rad] at low
  have raw := a.raw_rad hp s bad
  linarith only [raw, low, loss]

def fieldCharge (b : ℕ) (d : ℝ) :=
  (b:ℝ)^1000 * (2*d)^100 * ((2:ℝ)^(b^100))^100

/-- Any strict margin over the field charge suffices at high enough
    coefficient height. Split log h into log(h/r) + log r. -/
theorem room_of_margin {b : ℕ} {d h k r A : ℝ}
    (hk : 0 < k) (hh : 0 < h) (hr : 0 < r)
    (bound : fieldCharge b d ≤ A) (ha : 0 < A)
    (margin : 2*A = r*(k-A))
    (high : r*(1+log k + log r) < h) : room b d h (k*h) := by
  have logx := log_le_self (div_nonneg hh.le hr.le)
  rw [log_div hh.ne' hr.ne'] at logx
  have tl := (le_div_iff₀ hr).mp logx
  have z : 1+h+log (k*h) < h + 2*h/r := by
    rw [log_mul hk.ne' hh.ne', ← sub_lt_iff_lt_add', lt_div_iff₀ hr]
    linarith only [tl,high]
  have mul : A*(h + 2*h/r) = k*h := by
    field_simp
    linarith only [margin]
  unfold room
  rw [lt_div_iff₀ (by positivity),mul_right_comm]
  by_cases pos : 0 ≤ 1 + h + log (k*h)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound pos)
      ((mul_lt_mul_of_pos_left z ha).trans_eq mul)
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) (lt_of_not_ge pos).le)
      (mul_pos hk hh)

private theorem monotone_charge (b : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    fieldCharge b x ≤ fieldCharge b y := by
  unfold fieldCharge
  gcongr

/-- A fixed index with a suitable split has an explicit coefficient
    window. No bound on n beyond the supplied inequalities is imposed. -/
theorem largeCoefficients (build : TargetConstruction) (s : Parts n m k L)
    (hn : 3 < n) {r A t : ℝ} (hr : 0 < r) (ha : 0 < A)
    (bound : fieldCharge (digits (2^5800)) (2*m) ≤ A)
    (margin : 2*A = r*((k:ℝ)-A))
    (high : r*(1 + log k + log r) ≤ t)
    (scale : exp (1000 * (digits (2^5800):ℝ)^10000) ≤ k*t)
    (old : (((L.map (fun p => k/p)).sum : ℕ):ℝ) + 6 ≤ 0.604 * k)
    (loss : ((((L.map (fun p => k/p)).sum : ℕ):ℝ) + 6) * t +
        2*log (2*n:ℝ) + (L.length+3:ℝ) * log 2 ≤ 0.604 * (k * t))
    (hp : Admissible P Q)
    (large : 2*exp t < |(P:ℝ)| ∨ exp t ^ 2 < |(Q:ℝ)|) : NewPrime P Q n := by
  obtain ⟨K,_,_,a,span⟩ := with_span P Q hp m s.posM
  have hh : t < ht a.g := by
    by_contra! low
    have cmp := exp_le_exp.mpr low
    exact large.elim
      (fun h => h.not_ge ((a.coeff hp).1.trans (mul_le_mul_of_nonneg_left cmp (by norm_num))))
      (fun h => h.not_ge ((a.coeff hp).2.trans (pow_le_pow_left₀ (exp_pos _).le cmp _)))
  have pos : 0 < ht a.g := by linarith only [a.hsmall]
  have kp : (0:ℝ) < k := by exact_mod_cast s.posK
  apply effectiveAtHeight build a hp hn s span
  · exact (le_log_iff_exp_le (mul_pos kp pos)).mpr
      (scale.trans (mul_le_mul_of_nonneg_left hh.le kp.le))
  · apply room_of_margin kp pos hr _ ha margin (high.trans_lt hh)
    refine le_trans ?_ bound
    have md : (Module.finrank ℚ K:ℝ) ≤ 2*m := by exact_mod_cast a.degree
    exact monotone_charge _ (Nat.cast_nonneg _) md
  · linarith only [loss, mul_le_mul_of_nonneg_right old (sub_nonneg.mpr hh.le)]

/-- An explicit threshold on the coefficients for a given split.
    The two strict inequalities ensure positive denominators. -/
theorem fixedWindow (build : TargetConstruction) (s : Parts n m k L)
    (hn : 3 < n) {A : ℝ} (ha : 0 < A)
    (bound : fieldCharge (digits (2^5800)) (2*m) ≤ A)
    (margin : A < k)
    (old : (((L.map (fun p => k/p)).sum : ℕ):ℝ) + 6 < 0.604 * k) :
    let r := 2*A/((k:ℝ)-A)
    let t := max (r*(1+log k+log r))
      (max (exp (1000 * (digits (2^5800):ℝ)^10000) / k)
        ((2*log (2*n:ℝ) + (L.length+3:ℝ) * log 2) /
          (0.604 * k - ((((L.map (fun p => k/p)).sum : ℕ):ℝ) + 6))))
    ∀ P Q : ℤ, Admissible P Q → 2*exp t < |(P:ℝ)| ∨ exp t ^ 2 < |(Q:ℝ)| → NewPrime P Q n := by
  intro r t P Q hp large
  have kp : (0:ℝ) < k := by exact_mod_cast s.posK
  have d := sub_pos.mpr margin
  have hr : 0 < r := div_pos (mul_pos (by norm_num) ha) d
  refine largeCoefficients (t := t) build s hn hr ha bound
    (div_mul_cancel₀ _ d.ne').symm (le_max_left _ _) ?_ old.le ?_ hp large
  · rw [mul_comm (k:ℝ) t]
    exact (div_le_iff₀ kp).mp ((le_max_left _ _).trans (le_max_right _ _))
  · have aux : 2*log (2*n:ℝ) + (L.length+3:ℝ) * log 2 ≤
        t * (0.604 * k - ((((L.map (fun p => k/p)).sum : ℕ):ℝ) + 6)) :=
      (div_le_iff₀ (sub_pos.mpr old)).mp ((le_max_right _ _).trans (le_max_right _ _))
    linarith only [aux]

#print axioms fixedWindow
#print axioms largeCoefficients
#print axioms room_of_margin
#print axioms setup_floor
#print axioms room_floor
#print axioms effectiveAtHeight
end Granville
