import Stretch28
import Audit28

noncomputable section
namespace Granville.Envelope
open Real Finset OldBound Polynomial LayerPrimitive ExceptionAudit Audit28
variable {a b : ℂ} {m n d : ℕ} {P Q : ℤ}

lemma decompose (a : ℂ) (hb : b ≠ 0) (hn : 0<n) :
    ∏ i ∈ n.divisors, ‖piece a b i‖ = ‖a^n-b^n‖ := by
  have eq : (∏ d ∈ n.divisors, piece a b d) =
      ∏ d ∈ n.divisors, eval (a/b) (cyclotomic d ℂ) * b^d.totient := by
    apply prod_congr rfl
    intro d hd
    exact piece_eval (Nat.pos_of_mem_divisors hd) hb
  rw [← norm_prod, eq,prod_mul_distrib, ← eval_prod,prod_cyclotomic_eq_X_pow_sub_one hn,
    Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
  simp [div_pow,sub_mul,div_mul_cancel₀ _ (pow_ne_zero n hb)]

lemma shell (hm : 0 < m) (pa : 0 < ‖a‖) (hb : b ≠ 0) (ab : ‖b‖ ≤ ‖a‖)
    (hn : 0 < n) :
    log ‖piece (stretch m a) b n‖ ≥
      n.totient * log ‖stretch m a‖ - 4*m*log 2 := by
  let f (i : ℕ) := log ‖piece (stretch m a) b i‖ - i.totient*log ‖stretch m a‖
  let g (i : ℕ) := log ‖stretch m a^i-b^i‖ - i*log ‖stretch m a‖
  have sum : ∀ d > 0, ∑ i ∈ d.divisors, f i = g d := by
    intro d hd
    have nz : ∏ i ∈ d.divisors, ‖piece (stretch m a) b i‖ ≠ 0 := by
      rw [decompose _ hb hd]
      exact norm_ne_zero_iff.mpr (residual hm pa ab hd).1
    unfold f g
    rw [sum_sub_distrib, ← log_prod (prod_ne_zero_iff.mp nz),decompose _ hb hd,
      ← sum_mul, ← Nat.cast_sum,Nat.sum_totient]
  have bound : ∀ d > 0, |g d| ≤ cost (2*m) d := fun _ hd => (residual hm pa ab hd).2
  have v := (abs_le.mp (mobius hn sum bound)).1
  unfold f at v
  push_cast at v
  linarith

lemma old_eq (hp : Admissible P Q) (hn : 1<n)
    (hs : (P:ℂ)=a+b) (hq : (Q:ℂ)=a*b) (hb : b ≠ 0) :
    ‖a-b‖ * (old P Q n (factors n):ℝ) =
      ∏ i ∈ n.divisors.erase n, ‖piece a b i‖ := by
  have pos : 0<n := by omega
  have nz : (last P Q n:ℝ) ≠ 0 := by
    have h := Int.natAbs_pos.mpr (hp.2.2.2.2 n pos)
    rw [← old_last pos] at h
    exact_mod_cast (Nat.pos_of_mul_pos_right h).ne'
  apply mul_left_cancel₀ nz
  conv_rhs => rw [Audit28.exact_piece hp hn a b hs hq, mul_prod_erase _ (fun i => ‖piece a b i‖)
    (Nat.mem_divisors.mpr ⟨dvd_refl n,pos.ne'⟩),decompose _ hb pos,
    ← LucasContact.binet a b hs hq,norm_mul,norm_int,← old_last pos,Nat.cast_mul]
  ring

lemma stretch_piece (m : ℕ) (ab : ‖b‖ ≤ ‖a‖) (hd : 0 < d) :
    exp (1/(2*(m:ℝ))) ^ d.totient * ‖piece a b d‖ ≤ ‖piece (stretch m a) b d‖ := by
  rw [piece,piece,norm_prod,norm_prod,← Complex.card_primitiveRoots,← prod_const,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro ζ hζ
  apply outward
  rw [norm_mul, ((mem_primitiveRoots hd).mp hζ).norm'_eq_one hd.ne',one_mul]
  exact ab

def loss (n m : ℕ) : ℝ := ((n:ℝ)-n.totient)/(2*m) + 4*m*log 2 + log 2

lemma compress (hm : 0 < m) (pa : 0 < ‖a‖) (hb : b ≠ 0) (ab : ‖b‖ ≤ ‖a‖)
    (hn : 1 < n) :
    (∏ i ∈ n.divisors.erase n, ‖piece a b i‖) ≤
      exp (((n:ℝ)-n.totient)*log ‖a‖ + loss n m) := by
  have hp : 0 < n := by omega
  have mem := Nat.mem_divisors.mpr ⟨dvd_refl n,hp.ne'⟩
  let s := stretch m a
  have p : 0 < ‖s‖ := by rw [show s=stretch m a from rfl,size]; positivity
  have full : ∏ i ∈ n.divisors, ‖piece s b i‖ ≠ 0 := by
    rw [decompose _ hb hp]
    exact norm_ne_zero_iff.mpr (residual hm pa ab hp).1
  have pn := lt_of_le_of_ne (norm_nonneg _) (prod_ne_zero_iff.mp full n mem).symm
  let t := exp (1/(2*(m:ℝ)))
  have j : ∏ i ∈ n.divisors.erase n, t^i.totient * ‖piece a b i‖ ≤
      ∏ i ∈ n.divisors.erase n, ‖piece s b i‖ := by
    apply prod_le_prod₀ (fun _ _ => by unfold t; positivity)
    exact fun i hi => stretch_piece _ ab (Nat.pos_of_mem_divisors (mem_erase.mp hi).2)
  rw [prod_mul_distrib, prod_pow_eq_pow_sum] at j
  let D := ∑ i ∈ n.divisors.erase n, i.totient
  have eq : (D:ℝ) + n.totient = n := by
    exact_mod_cast (sum_erase_add _ Nat.totient mem).trans (Nat.sum_totient n)
  have ss : log ‖s‖ = 1/(m:ℝ) + log ‖a‖ := by
    rw [show s=stretch m a from rfl,size,log_mul (exp_pos _).ne' pa.ne',log_exp]
  have e := shell hm pa hb ab hp
  change _ ≤ log ‖piece s b n‖ at e
  have hi : ‖s^n-b^n‖ ≤ 2*‖s‖^n := by
    have sb : ‖b‖ ≤ ‖s‖ := by
      rw [show s=stretch m a from rfl,size]
      exact ab.trans (le_mul_of_one_le_left pa.le (one_le_exp (by positivity)))
    apply (norm_sub_le _ _).trans
    rw [norm_pow,norm_pow,two_mul]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) sb _)
  apply le_of_mul_le_mul_left _ (show 0 < ‖piece s b n‖ * t^D by unfold t; positivity)
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left j pn.le).trans
  rw [mul_prod_erase _ (fun i => ‖piece s b i‖) mem, decompose _ hb hp]
  apply hi.trans
  apply (log_le_log_iff (by positivity) (by unfold t; positivity)).mp
  rw [log_mul (by norm_num) (by positivity),log_pow,log_mul (by unfold t; positivity)
    (by positivity),log_exp,log_mul pn.ne' (by unfold t; positivity),log_pow]
  unfold t loss
  rw [log_exp,show (D:ℝ)=n-(n.totient:ℝ) by linarith]
  change (n.totient:ℝ)*log ‖s‖ - _ ≤ _ at e
  rw [ss] at e ⊢
  linarith [show ((n:ℝ)-n.totient)/(2*m) =
    ((n:ℝ)-n.totient)*(1/(2*m)) by ring,
    show (1:ℝ)/(2*m)=(1/m)/2 by ring,
    show ((n:ℝ)-n.totient)*(1/(2*(m:ℝ))) = ((n:ℝ)-n.totient)*(1/(m:ℝ))/2 by ring]

#print axioms compress
end Granville.Envelope
