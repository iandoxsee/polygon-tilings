import GridSignLift

/-! Summing the threshold counts over all permitted labels.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.GridPeriod
open Finset
variable {a m p q t i : ℕ}

theorem orderedThreshold (ha : 0<a) (hq : 0<q) (hp : 0<p)
    (hi : i*p < a*q*t) (m b : ℕ) :
    i*(m*p^(b+1))/(2*a*q) ≤ t*(m*p^(b+1)/p)/2 := by
  rw [pow_succ, ← mul_assoc m, Nat.mul_div_cancel _ hp]
  have h := Nat.mul_le_mul_right (m*p^b) hi.le
  have he : i*(m*p^b*p) ≤ (a*q)*(t*(m*p^b)) := by
    rw [← mul_assoc (a*q), ← mul_assoc i, mul_right_comm i]
    exact h
  rw [show 2*a*q=a*q*2 by ring, ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right ((Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha hq)).mpr
    (by omega))

variable {K : Type*} [AddCommGroup K]

def thresholdTotal (m p a q t b : ℕ) (labels : Finset ℕ) (f : ℕ → ℕ → K) :=
  ∑ i ∈ labels, ∑ j ∈ Ico (i*(m*p^(b+1))/(2*a*q)+1) (t*(m*p^(b+1)/p)/2+1), f i j

theorem totalPeriod (ha : 0<a) (hq : 0<q) (hm : 0<m) (hp : Odd p)
    (labels : Finset ℕ) (bound : ∀ i ∈ labels, i*p<a*q*t)
    (f : ℕ → ℕ → K) (per : ∀ i ∈ labels, ∀ j, f i (m+j)=f i j)
    (zero : ∀ i ∈ labels, countTo (f i) m = 0)
    {b c : ℕ} (eq : p^(b+1) ≡ p^(c+1) [MOD 2*a*q]) :
    thresholdTotal m p a q t b labels f = thresholdTotal m p a q t c labels f := by
  refine sum_congr rfl ?_
  intro i hi
  exact thresholdPeriod hm _ (per i hi) (zero i hi) hp t i b c eq
    (orderedThreshold ha hq hp.pos (bound i hi) m b)
    (orderedThreshold ha hq hp.pos (bound i hi) m c)

end FirstPrimes.GridPeriod
