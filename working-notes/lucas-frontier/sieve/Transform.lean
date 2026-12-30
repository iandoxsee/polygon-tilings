import Inverse

/-! The finite Fourier transform of the folded sign, and the unfolded correction.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N : ℕ} {ξ z : K}

lemma adjacent (K : Type*) [Field K] [CharP K 2] (ho : Odd N) {x : ℕ} (hx : x < N) :
    W K N (x+1) + W K N x = 1 + if x = N/2 then (1:K) else 0 := by
  obtain ⟨n,rfl⟩ := ho
  unfold W
  have ht : (2*n+1)/2 = n := by omega
  rw [ht]
  by_cases h : x = n
  · rw [if_pos h, show min (x+1) (2*n+1-(x+1)) = min x (2*n+1-x) by omega,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
  rw [if_neg h, add_zero]
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [show min (x+1) (2*n+1-(x+1)) = min x (2*n+1-x)+1 by omega,
      Nat.cast_add, Nat.cast_one, add_comm _ (1:K), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [show min x (2*n+1-x) = min (x+1) (2*n+1-(x+1))+1 by omega,
      Nat.cast_add, Nat.cast_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem transform (ho : Odd N) (hz : z^N=1) (hn : z ≠ 1) :
    (1+z) * (∑ x ∈ range N, W K N x * z^x) = z^(N/2+1) := by
  have hp := ho.pos
  have shift := sum_range_succ' (fun x => W K N x * z^x) N
  rw [sum_range_succ] at shift
  have he : W K N N = 0 := by simp [W]
  have hb : W K N 0 = 0 := by simp [W]
  simp only [he,hb,zero_mul,add_zero] at shift
  have hs := geom_sum_mul z N
  rw [hz,sub_self] at hs
  have hg := (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hn)
  rw [add_mul, one_mul]
  conv_lhs => lhs; rw [shift]
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ x ∈ range N, (1 + if x = N/2 then (1:K) else 0) * z^(x+1) := by
      refine sum_congr rfl ?_
      intro x hx
      rw [← adjacent K ho (mem_range.mp hx), pow_succ]
      ring
    _ = _ := by
      simp only [add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib]
      rw [sum_ite_eq', if_pos (mem_range.mpr (show N/2 < N by omega))]
      simp_rw [pow_succ, ← sum_mul, hg, zero_mul, zero_add]

theorem transformSquare (ho : Odd N) {t : K} (ht : t^N=1) (hn : t ≠ 1) :
    (∑ x ∈ range N, W K N x * (t^2)^x) = t/(1+t^2) := by
  have hs : t^2 ≠ 1 := by
    intro h
    apply hn
    have he : 2*(N/2)+1=N := by obtain ⟨n,rfl⟩ := ho; omega
    rwa [← he, pow_succ, pow_mul, h, one_pow, one_mul] at ht
  have hf : 1 + t^2 ≠ 0 := by
    intro hh
    have e : t^2 = -(1:K) := eq_neg_of_add_eq_zero_right hh
    exact hs (e.trans (CharTwo.neg_eq _))
  have hg : (t^2)^N=1 := by rw [← pow_mul, mul_comm, pow_mul, ht, one_pow]
  have H := transform ho hg hs
  rw [← pow_mul, show 2*(N/2+1)=N+1 by obtain ⟨n,rfl⟩ := ho; omega,
    pow_succ t N, ht, one_mul] at H
  exact (eq_div_iff hf).mpr ((mul_comm _ _).trans H)

def unfolded (ξ : K) (N a : ℕ) : K :=
  ∑ i ∈ range N with N.Coprime i, ξ^(2*i) / (ξ^(i*a) + (ξ^(i*a))⁻¹)

theorem traceCorrection (ho : Odd N) (root : IsPrimitiveRoot ξ N) {a : ℕ}
    (ha : ¬ N ∣ a) :
    unfolded ξ N a = target K N a := by
  rw [← corrected ho root a]
  unfold unfolded expanded
  simp_rw [mul_sum]
  rw [sum_comm (s := range N)]
  refine sum_congr rfl ?_
  intro i hi
  have hc := (mem_filter.mp hi).2
  have hu : ξ^(i*a) ≠ 1 := mt (root.pow_eq_one_iff_dvd (i*a)).mp
    (fun h => ha (hc.dvd_of_dvd_mul_left h))
  have ht : (ξ^(i*a))^N = 1 := by rw [← pow_mul, mul_comm, pow_mul,root.pow_eq_one,one_pow]
  have nz : ξ^(i*a) ≠ 0 := by
    intro h
    simp [h,ho.pos.ne'] at ht
  have eq : ξ^(2*i) / (ξ^(i*a) + (ξ^(i*a))⁻¹) =
      ξ^(2*i) * (ξ^(i*a) / (1+(ξ^(i*a))^2)) := by
    rw [← mul_div_assoc, ← mul_div_mul_right _ _ nz, add_mul, inv_mul_cancel₀ nz, pow_two, add_comm]
  rw [eq, ← transformSquare ho ht hu, mul_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [mul_left_comm, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2
  ring

end FirstPrimes.Spacing
