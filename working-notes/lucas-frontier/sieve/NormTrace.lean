import CycloPlaces
import Ramanujan

/-! The real trace of the cyclotomic generator is the Möbius value.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CycloFixed
open FirstPrimes.TracePlaces FirstPrimes.LatticeBridge Finset ArithmeticFunction
variable {m : ℕ}

theorem theta_trace (hm : 3 < m) (om : Odd m) :
    (∑ j, (real hm).σ j (theta m)) = (moebius m:ℝ) := by
  have trunc : (∑ j, (real hm).σ j (theta m)) = ∑ j ∈ places m, TracePlaces.trace m j := by
    apply sum_bij (fun j _ => (idx hm j).val) (fun j _ => (idx hm j).property)
    · exact fun _ _ _ _ h => (idx hm).injective (Subtype.ext h)
    · intro j hj
      exact ⟨(idx hm).symm ⟨j,hj⟩,mem_univ _,by simp⟩
    · intro j _
      rw [←pf_gen hm, real_gen]
  rw [trunc]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_intCast]
  have hi : (∑ j ∈ places m, (root m ^ j)⁻¹) = ∑ j ∈ high m, root m ^ j := by
    apply sum_bij (fun j _ => m-j) (fun _ h => rev_low hm h)
    · intro i hi j hj e
      have := (mem_filter.mp hi).2.2
      have := (mem_filter.mp hj).2.2
      omega
    · intro j hj
      have := (info hm (mem_filter.mp hj).1).2.1
      exact ⟨_,rev_high hm om hj,by omega⟩
    · intro i hi
      have le := (mem_filter.mp hi).2.2
      rw [pow_sub₀ _ ((prim hm).ne_zero (by omega)) (by omega), (prim hm).pow_eq_one,one_mul]
  simp_rw [(pair m _).2]
  rw [sum_add_distrib,hi,←TracePlaces.split]
  unfold high
  rw [sum_filter_add_sum_filter_not]
  have eq := Spacing.ramanujan om.pos (prim hm) 1
  simp only [mul_one] at eq
  unfold low
  rw [eq, sum_eq_single 1]
  · simp
  · intro j _ ne
    simp [Nat.dvd_one, ne]
  · exact fun h => (h (Nat.one_mem_divisors.mpr om.pos.ne')).elim

theorem trace_one (hm : 3<m) (om : Odd m) (sf : Squarefree m) :
    (∑ j, (real hm).σ j (theta m)) = 1 ∨ (∑ j, (real hm).σ j (theta m)) = -1 := by
  rw [theta_trace hm om, moebius_apply_of_squarefree sf]
  push_cast
  exact neg_one_pow_eq_or ..

#print axioms trace_one
end FirstPrimes.CycloFixed
