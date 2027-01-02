import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace Granville.Envelope
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def step (k d : ℕ) := log (((d:ℝ)+k)/d)
def cost (k d : ℕ) := step k d - step k (d+k)

lemma cost_nonneg (k : ℕ) {d : ℕ} (hd : 0 < d) : 0 ≤ cost k d := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  unfold cost step
  push_cast
  apply sub_nonneg.mpr
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) d0]
  nlinarith

private lemma choose (k n : ℕ) :
    ∑ i ∈ range n, step k (i+1) = log ((k+n).choose k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, step, ← log_mul (by exact_mod_cast
      (Nat.choose_pos (show k ≤ k+n by omega)).ne') (by positivity)]
    congr 1
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    have h := Nat.choose_mul_succ_eq (k+n) k
    rw [show k+n+1-k = n+1 by omega, show k+n+1 = n+1+k by omega] at h
    rw [show k+n.succ = n+1+k by omega]
    exact_mod_cast h

theorem total (k n : ℕ) :
    ∑ i ∈ range n, cost k (i+1) ≤ (k+k:ℝ)*log 2 := by
  let f := fun i : ℕ => step k (i+1)
  have h := sum_range_add f k n
  have h' := sum_range_add f n k
  rw [Nat.add_comm k n] at h
  have s : 0 ≤ ∑ x ∈ range k, f (n+x) := by
    apply sum_nonneg
    intro i _
    apply log_nonneg
    rw [one_le_div (by positivity)]
    simp
  have p : 0 < (↑((k+k).choose k):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have c := log_le_log p (Nat.cast_le (α:=ℝ) |>.mpr (Nat.choose_le_two_pow (k+k) k))
  rw [Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_ofNat,← choose k k] at c
  have eq (i : ℕ) : cost k (i+1) = f i - f (k+i) := by
    simp only [cost,f,show i+1+k=k+i+1 by omega]
  simp_rw [eq, sum_sub_distrib]
  change ∑ i ∈ range k, f i ≤ _ at c
  linarith only [s,c,h,h']

theorem divisors (k n : ℕ) :
    ∑ i ∈ n.divisors, cost k i ≤ (k+k:ℝ)*log 2 := by
  have sub : n.divisors ⊆ (range n).image (fun i => i+1) := by
    intro d h
    have p := Nat.pos_of_mem_divisors h
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)
      (Nat.mem_divisors.mp h).1
    exact mem_image.mpr ⟨d-1,mem_range.mpr (by omega),by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans ?_
  · intro d h _
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact cost_nonneg _ (by omega)
  rw [sum_image (by intro x _ y _ h; exact Nat.succ.inj h)]
  exact total _ _

theorem mobius {f g : ℕ → ℝ} {k n : ℕ} (hn : 0<n)
    (h : ∀ d > 0, ∑ i ∈ d.divisors, f i = g d)
    (b : ∀ d > 0, |g d| ≤ cost k d) :
    |f n| ≤ (k+k:ℝ)*log 2 := by
  have e := sum_eq_iff_sum_mul_moebius_eq.mp h n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (μ i:ℝ)*g j)] at e
  rw [← e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (divisors k n))
  intro d hd
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast
    (abs_moebius_le_one (n:=n/d)))).trans (b d (Nat.pos_of_mem_divisors hd))

end Granville.Envelope
