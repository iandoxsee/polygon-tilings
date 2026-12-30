import Lifts
import Ramanujan

/-! Divisor target and paired row comparison at odd conductors.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N : ℕ} {ξ : K}

def oneTerm (K : Type*) [Field K] (h a : ℕ) : K :=
  ∑ r ∈ range h, if h ∣ 1+a*r then W K h r else 0

def target (K : Type*) [Field K] (N a : ℕ) : K :=
  ∑ h ∈ N.divisors, if Squarefree (N/h) then oneTerm K h a else 0

def expanded (ξ : K) (N a : ℕ) : K :=
  ∑ x ∈ range N, W K N x *
    ∑ i ∈ range N with N.Coprime i, ξ ^ (i*(2*(1+a*x)))

theorem corrected (ho : Odd N) (root : IsPrimitiveRoot ξ N) (a : ℕ) :
    expanded ξ N a = target K N a := by
  unfold expanded target
  simp_rw [ramanujan_odd ho root, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro h hh
  by_cases sf : Squarefree (N/h)
  · have hd := (Nat.mem_divisors.mp hh).1
    have hc := (Nat.coprime_two_left.mpr ho).symm.of_dvd_left (Nat.div_dvd_of_dvd hd)
    have ht := fiberSum K (Nat.pos_of_mem_divisors hh) (Nat.coprime_two_left.mp hc.symm) a
    rw [Nat.div_mul_cancel hd] at ht
    simpa [sf,mul_ite,oneTerm] using ht
  · simp [sf]

theorem paired (ho : Odd N) (root : IsPrimitiveRoot ξ N) (a M : ℕ)
    (offset : ℕ → K) (period : offset (a+M) = offset a) (F : ℕ → K)
    (before : F a = expanded ξ N a + offset a)
    (after : F (a+M) = expanded ξ N (a+M) + offset (a+M)) :
    F a + F (a+M) = target K N a + target K N (a+M) := by
  rw [before, after, period, corrected ho root, corrected ho root, add_add_add_comm,
    CharTwo.add_self_eq_zero, add_zero]

end FirstPrimes.Spacing
