import Route42
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Granville.Tree42
open Real

lemma lg_bound (n : ℕ) : log n ≤ (lg n : ℝ)/10 := by
  unfold lg
  split
  · interval_cases n <;> simp
  · have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h : (n : ℝ) < 2 ^ (n.log2+1) := by exact_mod_cast Nat.lt_log2_self
    have z := log_le_log hn h.le
    rw [log_pow] at z
    push_cast at *
    linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n.log2),
      log_two_lt_d9]

/-- The real logarithmic cost divided by the variable product decreases. -/
lemma log_transport {n u : ℝ} (hn : 3 ≤ n) (hu : 1 ≤ u) :
    log (n*u) ≤ u * log n := by
  have un : 0 < u := by linarith
  have ln : 1 ≤ log n := by linarith [log_le_log (by norm_num : (0:ℝ)<3) hn,log_three_gt_d9]
  rw [log_mul (by linarith) un.ne']
  nlinarith [log_le_sub_one_of_pos un]

lemma persist {h floor gain cost : ℝ} (hf : 0 ≤ floor) (hc : 0 ≤ cost)
    (hh : floor ≤ h) (test : cost < floor*gain) : cost < h*gain := by
  have pos : 0 ≤ gain := by
    by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos hf bad.le]
  exact test.trans_le (mul_le_mul_of_nonneg_right hh pos)

/-- Bounded or unbounded list length, with k the large cofactor.
    S is the sum of its prime reciprocals, C its totient.
    M bounds both label log costs. E is the real loss after division by φ(m). -/
theorem large_cut {k S C M j E h : ℝ}
    (hk : 10000 ≤ k) (hs : S ≤ 0.16) (hc : (1-S)*k ≤ C)
    (hm : M ≤ 3*log k) (hj : j ≤ log k) (he : E ≤ 8*log k)
    (hh : 1/3 ≤ h) :
    8+M+0.35*j < h*(0.119*k-1.5-S*k/2-11/k) ∧
    10.15*(5.5+M)+E < h*(C-0.6761*k-10.15) := by
  have kp : 0 < k := by linarith
  have lk := log_le_sub_one_of_pos (show 0 < k/2^14 by positivity)
  rw [log_div kp.ne' (by norm_num),log_pow] at lk
  norm_num at lk
  have L : log k ≤ 8.8 + k/16384 := by linarith [log_two_lt_d9]
  have sk := mul_le_mul_of_nonneg_right hs kp.le
  have inv : 11/k ≤ 1 := by rw [div_le_iff₀ kp]; linarith
  have lp := log_nonneg (by linarith : 1 ≤ k)
  constructor
  · apply lt_of_le_of_lt (show 8+M+0.35*j ≤ 8+3.35*log k by linarith)
    apply persist (by norm_num) (by positivity) hh
    linarith
  · apply lt_of_le_of_lt (show 10.15*(5.5+M)+E ≤ 10.15*(5.5+3*log k)+8*log k by linarith)
    apply persist (by norm_num) (by positivity) hh
    linarith

#print axioms large_cut

def delta (m : ℕ) : ℕ := if m = 1 then 1500 else 1000
def inherited (s : List ℕ) := (s.map fun q => s.prod/q).sum

/-- Exact meaning of a successful nonreal integer comparison. -/
theorem d6 {pre suf : List ℕ} {H n W t : ℕ} {h : ℝ}
    (yes : test false H n W t pre suf = true) (hh : ↑H/3 ≤ h) :
    let m := pre.prod
    let k : ℝ := suf.prod
    30 ≤ k ∧ log ((m/m.gcd 6 : ℕ) : ℝ)+8+log 2/2*suf.length <
     h*(0.119*k-(delta m : ℝ)/1000-(inherited suf : ℝ)/2-11/k) := by
  dsimp only
  simp only [test, Bool.and_eq_true, Bool.false_eq_true, ite_false, decide_eq_true_eq] at yes
  let m := pre.prod
  let k := suf.prod
  let b := inherited suf
  let l := lg (m/m.gcd 6)
  have y : (H:ℝ)*(11000+k*((delta m:ℝ)+500*b))+3*k*(100*l+8000+350*suf.length)
      < H*k*119*(k:ℝ) := by exact_mod_cast yes.2
  have hk : (30:ℝ) ≤ k := by exact_mod_cast yes.1
  refine ⟨hk,?_⟩
  apply lt_of_le_of_lt (b := (l:ℝ)/10+8+0.35*suf.length)
  · have z := lg_bound (m/m.gcd 6)
    change _ ≤ (l:ℝ)/10 at z
    linarith [mul_le_mul_of_nonneg_right log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) suf.length)]
  apply persist (by positivity) (by positivity) hh
  have kp : 0 < (k:ℝ) := by linarith
  change _ < _ * (0.119*(k:ℝ)-(delta m:ℝ)/1000-(b:ℝ)/2-11/(k:ℝ))
  field_simp
  linarith only [y]

/-- The real test includes the extra tame label cost, even on terminal lists. -/
theorem c30 {pre suf : List ℕ} {H n W t : ℕ} {h B : ℝ}
    (yes : test true H n W t pre suf = true) (hh : ↑H/3 ≤ h)
    (loss : B ≤ (W:ℝ)*t/10) :
    let m := pre.prod
    let k : ℝ := suf.prod
    let f : ℝ := ph pre
    30 ≤ k ∧ 10.15*f*(5.5+log ((m/m.gcd 30 : ℕ) : ℝ))+B+log n <
      h*((ph suf:ℝ)*f-f*(0.6761*k+10.15)) := by
  dsimp only
  simp only [test, Bool.and_eq_true, ite_true, decide_eq_true_eq] at yes
  let m := pre.prod
  let k := suf.prod
  let f := ph pre
  let l := lg (m/m.gcd 30)
  have y : (H:ℝ)*f*(6761*k+101500)+3*(10150*f*(55+l)+1000*(W*(t:ℝ)+lg n))
      < H*10000*f*(ph suf:ℝ) := by exact_mod_cast yes.2
  refine ⟨by exact_mod_cast yes.1,?_⟩
  apply lt_of_le_of_lt (b := 10.15*(f:ℝ)*(5.5+(l:ℝ)/10)+((W:ℝ)*t+lg n)/10)
  · have z := lg_bound (m/m.gcd 30)
    change _ ≤ (l:ℝ)/10 at z
    change 10.15*(f:ℝ)*(5.5+log ((m/m.gcd 30 : ℕ) : ℝ))+B+log n ≤ _
    linarith only [loss,lg_bound n,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) f)]
  apply persist (by positivity) (by positivity) hh
  change _ < _ * ((ph suf:ℝ)*f-(f:ℝ)*(0.6761*k+10.15))
  linarith only [y]

#print axioms d6
#print axioms c30

/-- Uniform choice of suffix length once nine factors are exceeded.
    The first omitted prime is at least wheel i. -/
theorem split_many (r : ℕ) (hr : 10 ≤ r) :
    let j := (r+3)/4
    let i := r-j
    3 ≤ j ∧ 7 ≤ i ∧ i ≤ 3*j ∧ r-1 ≤ 2*i-3 ∧ 25*j ≤ 4*wheel i := by
  dsimp only
  unfold wheel
  split_ifs <;> omega

/-- If the large product grows by a factor u, a valid nonreal
    comparison continues to hold. b is the inherited coefficient. -/
theorem grow_d6 {k h u b b' c d : ℝ}
    (hk : 0 < k) (hh : 0 ≤ h) (hu : 1 ≤ u) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb : b' ≤ u*b)
    (start : c < h*(0.119*k-d-b/2-11/k)) :
    c < h*(0.119*(k*u)-d-b'/2-11/(k*u)) := by
  have ku : k ≤ k*u := by nlinarith
  have inv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 11) hk ku
  have sc := mul_le_mul_of_nonneg_left (show 0 ≤ 11/k by positivity) (sub_nonneg.mpr hu)
  calc
    c ≤ u*c := by nlinarith
    _ < u*(h*(0.119*k-d-b/2-11/k)) := mul_lt_mul_of_pos_left start (by linarith)
    _ = h*(u*(0.119*k-d-b/2-11/k)) := by ring
    _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hh; nlinarith

/-- Here f=φ(m), F=φ(k), F'=φ(k') and e is the coefficient
    of log n. The same label is retained throughout a branch. -/
theorem grow_c30 {f F F' k h u c e n : ℝ} (hn : 3 ≤ n)
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hu : 1 ≤ u) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hF : u*F ≤ F')
    (start : c+e*log n < h*(F*f-f*(0.6761*k+10.15))) :
    c+e*log (n*u) < h*(F'*f-f*(0.6761*(k*u)+10.15)) := by
  calc
    c+e*log (n*u) ≤ u*(c+e*log n) := by
      nlinarith [mul_le_mul_of_nonneg_left (log_transport hn hu) he]
    _ < u*(h*(F*f-f*(0.6761*k+10.15))) := mul_lt_mul_of_pos_left start (by linarith)
    _ = h*(u*(F*f-f*(0.6761*k+10.15))) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hh
      nlinarith [mul_le_mul_of_nonneg_right hF hf]

#print axioms split_many
#print axioms grow_d6
#print axioms grow_c30
end Granville.Tree42
