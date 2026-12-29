import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import PadeRemainder
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exact vanishing and nonvanishing of the rational Padé convolution.
No positivity of an integral or analytic identities are required. -/
namespace FirstPrimes.PadeDet
open Polynomial Finset
noncomputable section

/-- Rising factorial (u)_n. -/
def R (u : ℚ) (n : ℕ) := (ascPochhammer ℚ n).eval u

@[simp] theorem R_zero (u : ℚ) : R u 0 = 1 := by simp [R]
@[simp] theorem R_one (u : ℚ) : R u 1 = u := by simp [R]
theorem R_succ (u : ℚ) (n : ℕ) : R u (n+1) = R u n * (u+n) :=
  ascPochhammer_succ_eval _ _

theorem R_add (u : ℚ) (m j : ℕ) :
    R u (m+j) = R u m * R (u+m) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, R_succ, ih, R_succ (u+m),Nat.cast_add]
    ring

theorem R_swap (u : ℚ) (m j : ℕ) :
    R u m * R (u+m) j = R u j * R (u+j) m := by
  rw [← R_add,← R_add,add_comm m]

theorem R_neg (k j : ℕ) (h : j ≤ k) : R (-(k:ℚ)) j ≠ 0 := by
  intro hz
  obtain ⟨i,hi,hk⟩ := (ascPochhammer_eval_eq_zero_iff j (-(k:ℚ))).mp hz
  rw [neg_neg] at hk
  have : i=k := Nat.cast_injective hk
  omega

theorem R_half (k j : ℕ) (h : j ≤ k) : R (1/2-(k:ℚ)) j ≠ 0 := by
  intro hz
  obtain ⟨i,hi,hk⟩ := (ascPochhammer_eval_eq_zero_iff j (1/2-(k:ℚ))).mp hz
  have hp : (i:ℚ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
  linarith

/-- As a function of j, (u+m)_j/(u)_j is a polynomial of degree at most m. -/
def trend (u : ℚ) (m : ℕ) : ℚ[X] :=
  C ((R u m)⁻¹) * (ascPochhammer ℚ m).comp (X+C u)

theorem degree_trend (u : ℚ) (m : ℕ) : (trend u m).natDegree ≤ m :=
  (natDegree_C_mul_le _ _).trans (by rw [natDegree_comp,natDegree_X_add_C,
    ascPochhammer_natDegree,mul_one])

theorem trend_eval (u : ℚ) (m : ℕ) (t : ℚ) :
    (trend u m).eval t = R (u+t) m / R u m := by
  rw [trend,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_C,add_comm t,div_eq_mul_inv,mul_comm]
  rfl

theorem trend_ratio (u : ℚ) (m j : ℕ) (hm : R u m ≠ 0) (hj : R u j ≠ 0) :
    (trend u m).eval (j:ℚ) = R (u+m) j / R u j := by
  rw [trend_eval,div_eq_div_iff hm hj,mul_comm,← R_swap,mul_comm]

/-- Taylor coefficients of (1-X)^(-1/2). -/
def c (n : ℕ) := R (1/2) n / (n.factorial : ℚ)
theorem c_ne (n : ℕ) : c n ≠ 0 :=
  div_ne_zero (ascPochhammer_pos n _ (by norm_num : (0:ℚ)<1/2)).ne'
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem c_succ (n : ℕ) : c (n+1) * ((n:ℚ)+1) = c n * (1/2+n) := by
  unfold c
  rw [R_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have nz : (n:ℚ)+1 ≠ 0 := by positivity
  field_simp

theorem c_shift (k j : ℕ) (h : j ≤ k) :
    c (k-j) * R (1/2-k) j = c k * R (-(k:ℚ)) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let n := k-(j+1)
    have e : k-j = n+1 := by unfold n; omega
    have eq : (k:ℚ) = (n:ℚ)+1+j := by exact_mod_cast (show k=n+1+j by omega)
    rw [R_succ,R_succ (-(k:ℚ)),← mul_assoc (c k),← ih (by omega),e]
    change c n * _ = _
    rw [show (1/2-(k:ℚ)+j) = -(1/2+n) by linarith,
      show (-(k:ℚ)+j) = -((n:ℚ)+1) by linarith]
    linear_combination R (1/2-(k:ℚ)) j * c_succ n

/-- Factor that multiplies the signed binomial coefficient in B. -/
def scale (a b j : ℕ) := R (-1/2-a) j / R (-((a+b:ℕ):ℚ)) j
def summand (a b k j : ℕ) := scale a b j * c (k-j)
theorem normalized (a b k j : ℕ) (hj : j ≤ k) :
    summand a b k j = c k * (R (-1/2-a) j / R (1/2-k) j) *
      (R (-(k:ℚ)) j / R (-((a+b:ℕ):ℚ)) j) := by
  have he := (eq_div_iff (R_half _ _ hj)).mpr (c_shift k j hj)
  rw [summand,scale,he]
  simp only [div_eq_mul_inv]
  ring

theorem alt_factor {b : ℕ} {u : ℚ} {f g : ℕ → ℚ}
    (he : ∀ j ≤ b, f j = u * g j) : alt b f = u * alt b g := by
  unfold alt
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [he j (by omega)]
  ring

/-- The interior terms reduce to a polynomial of degree ≤ b-1. -/
theorem middle_zero (a b k : ℕ) (hab : b ≤ a) (lo : a < k) (hi : k ≤ a+b) :
    alt b (summand a b k) = 0 := by
  let m := k-a-1
  let n := a+b-k
  let P := trend (1/2-k) m
  let Q := trend (-((a+b:ℕ):ℚ)) n
  have he : alt b (summand a b k) =
      c k * alt b (fun j => (P*Q).eval (j:ℚ)) := by
    apply alt_factor
    intro j hj
    have em : (1/2-(k:ℚ))+(m:ℚ) = -1/2-a := by
      have : (m:ℚ)+a+1=k := by exact_mod_cast (show m+a+1=k by unfold m; omega)
      linarith
    have en : -((a+b:ℕ):ℚ)+(n:ℚ) = -(k:ℚ) := by
      have : (n:ℚ)+k=((a+b:ℕ):ℚ) := by exact_mod_cast (show n+k=a+b by unfold n; omega)
      linarith
    dsimp only [P,Q]
    rw [normalized a b k j (by omega),eval_mul,
      trend_ratio _ m j (R_half _ _ (by unfold m; omega)) (R_half _ _ (by omega)),
      trend_ratio _ n j (R_neg _ _ (by unfold n; omega)) (R_neg _ _ (by omega)),
      em,en,mul_assoc]
  have deg : (P*Q).natDegree < b := by
    apply lt_of_le_of_lt (natDegree_mul_le.trans
      (Nat.add_le_add (degree_trend _ m) (degree_trend _ n)))
    unfold m n
    omega
  rw [he,finite_difference _ _ deg,mul_zero]

theorem next_ratio (k j : ℕ) (hj : j ≤ k) :
    R (-((k+1:ℕ):ℚ)) j / R (-(k:ℚ)) j = ((k+1:ℕ):ℚ) / (((k+1:ℕ):ℚ)-j) := by
  have hs := R_swap (-((k+1:ℕ):ℚ)) 1 j
  have nz : ((k+1:ℕ):ℚ) - j ≠ 0 := sub_ne_zero.mpr (by
    intro e
    have : k+1=j := Nat.cast_injective e
    omega)
  rw [div_eq_div_iff (R_neg _ _ hj) nz]
  rw [R_one,Nat.cast_one,show -((k+1:ℕ):ℚ)+1 = -(k:ℚ) by push_cast;ring,R_one] at hs
  linear_combination hs

/-- At the next coefficient one ratio is a simple pole in j. Removing
the degree b-1 part leaves a nonzero multiple of the reciprocal sum. -/
theorem next_ne (a b : ℕ) :
    alt b (summand a b (a+b+1)) ≠ 0 := by
  let k := a+b+1
  let P := trend (1/2-k) b
  have he : alt b (summand a b k) =
      (c k * k) * alt b (fun j => P.eval (j:ℚ) / ((k:ℚ)-j)) := by
    apply alt_factor
    intro j hj
    have em : (1/2-(k:ℚ))+(b:ℚ) = -1/2-a := by unfold k; push_cast;ring
    dsimp only [P]
    rw [normalized a b k j (by unfold k;omega),
        trend_ratio _ b j (R_half _ _ (by unfold k;omega)) (R_half _ _ (by unfold k;omega)), em,
        show R (-(k:ℚ)) j / R (-((a+b:ℕ):ℚ)) j = (k:ℚ) / ((k:ℚ)-j) from
          next_ratio (a+b) j (by omega)]
    simp only [div_eq_mul_inv]
    ring
  have hp : P.eval (k:ℚ) ≠ 0 := by
    rw [show P = _ from rfl,trend_eval,sub_add_cancel]
    exact div_ne_zero (ascPochhammer_pos _ _ (by norm_num : (0:ℚ)<1/2)).ne'
      (R_half _ _ (by unfold k;omega))
  have nk : (k:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold k;omega)
  rw [he]
  exact mul_ne_zero (mul_ne_zero (c_ne _) nk)
    (endpoint_poly P b k (by unfold k;omega) (degree_trend _ _) hp)

end
end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.middle_zero
#print axioms FirstPrimes.PadeDet.next_ne
