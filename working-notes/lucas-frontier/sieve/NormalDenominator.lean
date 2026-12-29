import NormalEuler

/-! A denominator bound independent of the prime dividing q. It comes
from splitting off the linear term in each formal power, not from v₂. -/

namespace FirstPrimes.Normal
open PowerSeries Finset
noncomputable section

def Whole (x : ℚ) : Prop := ∃ z : ℤ, (z:ℚ)=x

namespace Whole
variable {x y : ℚ}
theorem add (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,Int.cast_add _ _⟩
theorem sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,Int.cast_sub _ _⟩
theorem mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,Int.cast_mul _ _⟩
theorem nat (n : ℕ) : Whole n := ⟨n,Int.cast_natCast _⟩
theorem zero : Whole 0 := ⟨0,by simp⟩
theorem scale (q n : ℕ) (hx : Whole x) : Whole ((q:ℚ)^n*x) :=
  (show Whole ((q:ℚ)^n) by simpa using nat (q^n)).mul hx

theorem sum {α : Type*} {S : Finset α} {f : α → ℚ} (h : ∀ i∈S, Whole (f i)) :
    Whole (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem num (hx : Whole x) : (x.num:ℚ) = x := by
  obtain ⟨a,rfl⟩ := hx
  rw [Rat.num_intCast]
end Whole

/-- At the endpoints of the convolution one of the two factors has
index zero. Every interior term has two strictly positive indices. -/
theorem split_power (f : Series) (h0 : coeff 0 f = 1) (d k : ℕ) :
    coeff (k+1) (f^(d+1)) =
      coeff (k+1) (f^d) + coeff (k+1) f +
      ∑ i ∈ range k, coeff (i+1) (f^d)*coeff (k-i) f := by
  have h : coeff 0 (f^d) = 1 := by
    rw [coeff_zero_eq_constantCoeff] at h0 ⊢
    rw [map_pow,h0,one_pow]
  rw [pow_succ,coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (f^d)*coeff j f),sum_range_succ,sum_range_succ']
  simp only [Nat.sub_self,Nat.sub_zero,Nat.succ_sub_succ,h0,h,one_mul,mul_one]
  ring

/-- The part of the n-th coefficient of f^d after subtracting d f_n
uses at least two positive indices. They save two factors of q. -/
theorem nonlinear (f : Series) (h0 : coeff 0 f = 1) (n q : ℕ)
    (hb : ∀ j < n, Whole ((q:ℚ)^(2*j-1) * coeff j f)) (d : ℕ) :
    ∀ k < n, Whole ((q:ℚ)^(2*k) * (coeff (k+1) (f^d) - d * coeff (k+1) f)) := by
  induction d with
  | zero =>
    intro k _
    simp [coeff_one,Whole]
  | succ d ih =>
    intro k hk
    have terms (i : ℕ) (hi : i ∈ range k) :
        Whole ((q:ℚ)^(2*k) * (coeff (i+1) (f^d) * coeff (k-i) f)) := by
      rw [mem_range] at hi
      have ha : Whole ((q:ℚ)^(2*i+1) * coeff (i+1) (f^d)) := by
        have h := (Whole.nat d).mul (hb (i+1) (by omega))
        rw [show 2*(i+1)-1=2*i+1 by omega] at h
        have ht := ((Whole.nat q).mul (ih i (by omega))).add h
        convert ht using 1
        rw [pow_succ]
        ring
      rw [show 2*k=2*i+1+(2*(k-i)-1) by omega,pow_add,mul_mul_mul_comm]
      exact ha.mul (hb (k-i) (by omega))
    have hs := Whole.sum terms
    rw [← mul_sum] at hs
    convert (ih k hk).add hs using 1
    rw [split_power _ h0,Nat.cast_succ]
    ring

theorem denominator (F : Integral) (f : Series) (p q : ℕ)
    (h0 : coeff 0 f = 1) (he : f^q=(liftSeries F)^p) (n : ℕ) :
    Whole ((q:ℚ)^(2*n-1) * coeff n f) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨1,by simp [h0]⟩
    | succ n =>
      have h := nonlinear f h0 (n+1) q ih q n (by omega)
      have hw : Whole (coeff (n+1) (f^q)) := by
        rw [he,liftSeries,← map_pow,coeff_map]
        exact ⟨coeff (n+1) (F^p),rfl⟩
      convert (Whole.scale q (2*n) hw).sub h using 1
      rw [show 2*(n+1)-1=2*n+1 by omega,pow_succ]
      ring

theorem clears_series (F : Integral) (f : Series) (p q : ℕ)
    (h0 : coeff 0 f = 1) (he : f^q=(liftSeries F)^p) (n : ℕ) :
    Whole (((q:ℚ)^2)^n * coeff n f) := by
  cases n with
  | zero => exact ⟨1,by simp [h0]⟩
  | succ n =>
    have h := (Whole.nat q).mul (denominator F f p q h0 he (n+1))
    rw [← pow_mul,show 2*(n+1)=2*(n+1)-1+1 by omega,pow_succ',mul_assoc]
    exact h

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.nonlinear
#print axioms FirstPrimes.Normal.denominator
#print axioms FirstPrimes.Normal.clears_series
