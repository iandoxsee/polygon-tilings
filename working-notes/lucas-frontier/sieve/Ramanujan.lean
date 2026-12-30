import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-! Divisor correction at arbitrary odd conductor.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset ArithmeticFunction
variable {K : Type*} [Field K] {N : ℕ} {ξ : K}

lemma sieve (K : Type*) [Field K] (hn : 0 < N) (i : ℕ) :
    (∑ d ∈ N.divisors, if d ∣ i then (moebius d : K) else 0) =
      if N.Coprime i then 1 else 0 := by
  let f : ℕ → K := fun j => if j = 1 then 1 else 0
  have hi : ∀ n > 0, ∑ j ∈ Nat.divisors n, f j = (1:K) := by
    intro n hp
    simp [f, Nat.mem_divisors, hp.ne']
  have hg : 0 < N.gcd i := Nat.gcd_pos_of_pos_left _ hn
  have hm := (sum_eq_iff_sum_mul_moebius_eq (f := f) (g := fun _ => (1:K))).mp hi _ hg
  rw [Nat.sum_divisorsAntidiagonal (fun j _ => (moebius j : K) * 1)] at hm
  have hs : N.divisors.filter (fun d => d ∣ i) = (N.gcd i).divisors := by
    ext d
    simp [Nat.mem_divisors, hn.ne', hg.ne', Nat.dvd_gcd_iff]
  rw [← sum_filter, hs]
  simp only [Nat.coprime_iff_gcd_eq_one]
  simpa only [mul_one, f] using hm

lemma multiples {d : ℕ} (hn : 0 < N) (hd : d ∣ N) (a : ℕ) (root : IsPrimitiveRoot ξ N) :
    (∑ i ∈ range N with d ∣ i, ξ ^ (i*a)) =
    if N/d ∣ a then (↑(N/d) : K) else 0 := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  have he : d * (N/d) = N := Nat.mul_div_cancel' hd
  have hs : (∑ i ∈ range N with d ∣ i, ξ ^ (i*a)) =
      ∑ j ∈ range (N/d), (ξ ^ (d*a)) ^ j := by
    symm
    refine sum_bij (fun j _ => d*j) ?_ ?_ ?_ ?_
    · intro j hj
      refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
      simpa only [he] using Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hp
    · intro j _ k _ eq
      exact Nat.eq_of_mul_eq_mul_left hp eq
    · intro i hi
      obtain ⟨lt,h⟩ := mem_filter.mp hi
      obtain ⟨j,rfl⟩ := h
      refine ⟨j, mem_range.mpr ((Nat.mul_lt_mul_left hp).mp ?_), rfl⟩
      rw [he]
      exact mem_range.mp lt
    · intro j _
      rw [← pow_mul, mul_right_comm]
  rw [hs]
  have hz : ξ ^ (d*a) = 1 ↔ N/d ∣ a := by
    rw [root.pow_eq_one_iff_dvd]
    simpa only [he] using (Nat.mul_dvd_mul_iff_left (b := N/d) (c := a) hp)
  split_ifs with h
  · simp [hz.mpr h]
  · have hh : (ξ ^ (d*a)) ^ (N/d) = 1 := by
      rw [← pow_mul, mul_right_comm, he, pow_mul, root.pow_eq_one, one_pow]
    have ht := geom_sum_mul (ξ ^ (d*a)) (N/d)
    rw [hh, sub_self] at ht
    exact (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr (mt hz.mp h))

theorem ramanujan (hn : 0 < N) (root : IsPrimitiveRoot ξ N) (a : ℕ) :
    (∑ i ∈ range N with N.Coprime i, ξ ^ (i*a)) =
      ∑ h ∈ N.divisors, (moebius (N/h) : K) * (if h ∣ a then (h : K) else 0) := by
  rw [sum_filter]
  have ind (b : Prop) [Decidable b] (x : K) : (if b then x else 0) = (if b then 1 else 0)*x := by split <;> simp
  simp_rw [ind (_root_.Nat.Coprime N _) (ξ ^ (_ * a)), ← sieve K hn, sum_mul]
  rw [sum_comm, ← Nat.sum_div_divisors N
    (fun h => (moebius (N/h) : K) * (if h ∣ a then (h : K) else 0))]
  refine sum_congr rfl ?_
  intro d hd
  have hv := (Nat.mem_divisors.mp hd).1
  rw [Nat.div_div_self hv hn.ne', ← multiples hn hv a root, sum_filter, mul_sum]
  simp [ite_mul, mul_ite]

variable [CharP K 2]
theorem ramanujan_odd (ho : Odd N) (root : IsPrimitiveRoot ξ N) (a : ℕ) :
    (∑ i ∈ range N with N.Coprime i, ξ ^ (i*(2*a))) =
      ∑ h ∈ N.divisors, if Squarefree (N/h) ∧ h ∣ a then (1 : K) else 0 := by
  have hn : 0 < N := ho.pos
  rw [ramanujan hn root]
  refine sum_congr rfl ?_
  intro h hh
  have hd := (Nat.mem_divisors.mp hh).1
  have hc := (Nat.coprime_two_left.mpr ho).symm.of_dvd_left hd
  have ht : h ∣ 2*a ↔ h ∣ a := ⟨hc.dvd_of_dvd_mul_left, fun hx => dvd_mul_of_dvd_right hx _⟩
  have hh1 : (h:K) = 1 := by
    obtain ⟨k,rfl⟩ := Nat.coprime_two_left.mp hc.symm
    simp [two_mul, CharTwo.add_self_eq_zero]
  simp only [ht]
  by_cases sf : Squarefree (N/h)
  · simp [sf, moebius_apply_of_squarefree sf, CharTwo.neg_eq, hh1]
  · simp [sf, moebius_eq_zero_of_not_squarefree sf]

end FirstPrimes.Spacing
