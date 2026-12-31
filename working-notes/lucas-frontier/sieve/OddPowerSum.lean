import Ramanujan
import FiniteOdd
import Mathlib.Data.Nat.Squarefree

/-! The primitive-root power sum in characteristic two for an odd modulus.
Write m = H R with R the radical. In the Ramanujan sum the divisors h
with squarefree complementary divisor are precisely h = H d for d ∣ R.
When H ∣ i, Möbius inversion tests coprimality of i/H and R.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.OddPowerSum

open Finset ArithmeticFunction FiniteOdd

variable {K : Type*} [Field K] {m : ℕ} {ξ : K}

theorem rad_squarefree (m : ℕ) : Squarefree (rad m) := by
  unfold rad
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr ne)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree

theorem complement {h : ℕ} (hm : 0 < m) (hd : h ∣ m) :
    Squarefree (m/h) ↔ m / rad m ∣ h := by
  have dr : rad m ∣ m := Nat.prod_primeFactors_dvd m
  constructor
  · intro sf
    have sub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hm.ne'
    have dv : m/h ∣ rad m := by
      have ht := prod_dvd_prod_of_subset _ _ (fun i => i) sub
      rwa [Nat.prod_primeFactors_of_squarefree sf] at ht
    have ht := Nat.div_dvd_div_left dr dv
    rwa [Nat.div_div_self hd hm.ne'] at ht
  · intro ht
    have dv := Nat.div_dvd_div_left hd ht
    rw [Nat.div_div_self dr hm.ne'] at dv
    exact (rad_squarefree m).squarefree_of_dvd dv

theorem enumerate (hm : 0 < m) (root : IsPrimitiveRoot ξ m) (i : ℕ) :
    (∑ t ∈ primitiveRoots m K, t ^ i) =
      ∑ a ∈ range m with m.Coprime a, ξ ^ (a*i) := by
  letI : NeZero m := ⟨hm.ne'⟩
  symm
  refine sum_bij (fun a _ => ξ ^ a) ?_ ?_ ?_ ?_
  · intro a ha
    exact (mem_primitiveRoots hm).mpr (root.pow_of_coprime _ (mem_filter.mp ha).2.symm)
  · intro a ha b hb eq
    exact root.pow_inj (mem_range.mp (mem_filter.mp ha).1)
      (mem_range.mp (mem_filter.mp hb).1) eq
  · intro t ht
    obtain ⟨a, lt, co, eq⟩ := root.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hm).mp ht)
    exact ⟨a, mem_filter.mpr ⟨mem_range.mpr lt, co.symm⟩, eq⟩
  · intro a _
    exact pow_mul _ _ _

variable [CharP K 2]

theorem reindex (K : Type*) [Field K] [CharP K 2] (odd : Odd m) (i : ℕ) :
    (∑ h ∈ m.divisors, (moebius (m/h) : K) * (if h ∣ i then (h : K) else 0)) =
    ∑ d ∈ (rad m).divisors, if (m / rad m) * d ∣ i then (moebius d : K) else 0 := by
  have dr : rad m ∣ m := Nat.prod_primeFactors_dvd m
  let H := m / rad m
  have hpos : 0 < H := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dr) odd.pos
  have rpos : 0 < rad m := Nat.pos_of_dvd_of_pos dr odd.pos
  have factor : H * rad m = m := Nat.div_mul_cancel dr
  calc
    _ = ∑ h ∈ m.divisors with H ∣ h, if h ∣ i then (1 : K) else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro h hh
      have hd := (Nat.mem_divisors.mp hh).1
      have ho := (Nat.coprime_two_left.mpr odd).of_dvd_right hd
      have h1 : (h : K) = 1 := by
        obtain ⟨k, eq⟩ := Nat.coprime_two_left.mp ho
        rw [eq]
        simp [two_mul, CharTwo.add_self_eq_zero]
      by_cases hf : Squarefree (m/h)
      · have ht : H ∣ h := (complement odd.pos hd).mp hf
        simp [ht, moebius_apply_of_squarefree hf, CharTwo.neg_eq, h1]
      · have ht : ¬ H ∣ h := mt (complement odd.pos hd).mpr hf
        simp [ht, moebius_eq_zero_of_not_squarefree hf]
    _ = _ := by
      symm
      refine sum_bij (fun d _ => H*d) ?_ ?_ ?_ ?_
      · intro d hd
        refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, odd.pos.ne'⟩, dvd_mul_right _ _⟩
        exact (Nat.mul_dvd_mul_iff_left hpos).mpr (Nat.mem_divisors.mp hd).1 |>.trans
          (dvd_of_eq factor)
      · intro d _ e _ eq
        exact Nat.eq_of_mul_eq_mul_left hpos eq
      · intro h hh
        obtain ⟨mem, ⟨d, rfl⟩⟩ := mem_filter.mp hh
        refine ⟨d, Nat.mem_divisors.mpr ⟨?_, rpos.ne'⟩, rfl⟩
        apply (Nat.mul_dvd_mul_iff_left hpos).mp
        rw [factor]
        exact (Nat.mem_divisors.mp mem).1
      · intro d hd
        have sf := (rad_squarefree m).squarefree_of_dvd (Nat.mem_divisors.mp hd).1
        simp [H, moebius_apply_of_squarefree sf, CharTwo.neg_eq]

theorem power_sum (odd : Odd m) (root : IsPrimitiveRoot ξ m) (i : ℕ) :
    (∑ t ∈ primitiveRoots m K, t ^ i) =
      if Nat.gcd i m = m / rad m then (1 : K) else 0 := by
  rw [enumerate odd.pos root, Spacing.ramanujan odd.pos root, reindex K odd]
  have dr : rad m ∣ m := Nat.prod_primeFactors_dvd m
  let H := m / rad m
  have hpos : 0 < H := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dr) odd.pos
  have rpos : 0 < rad m := Nat.pos_of_dvd_of_pos dr odd.pos
  have factor : H * rad m = m := Nat.div_mul_cancel dr
  by_cases hit : H ∣ i
  · obtain ⟨u, rfl⟩ := hit
    have test : (H*u).gcd m = H ↔ (rad m).Coprime u := by
      calc
        _ ↔ (H*u).gcd (H * rad m) = H := by rw [factor]
        _ ↔ _ := by
          rw [Nat.gcd_mul_left, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm u]
          exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hpos (h.trans (Nat.mul_one H).symm),
            fun h => by rw [h, Nat.mul_one]⟩
    change (∑ d ∈ (rad m).divisors, if H*d ∣ H*u then (moebius d : K) else 0) =
      if (H*u).gcd m = H then 1 else 0
    simp only [Nat.mul_dvd_mul_iff_left hpos, test]
    exact Spacing.sieve K rpos u
  · have miss : i.gcd m ≠ m / rad m := fun eq => hit ((dvd_of_eq eq.symm).trans (Nat.gcd_dvd_left i m))
    rw [if_neg miss]
    apply sum_eq_zero
    intro d _
    exact if_neg (fun h => hit ((dvd_mul_right H d).trans h))

#print axioms rad_squarefree
#print axioms complement
#print axioms enumerate
#print axioms reindex
#print axioms power_sum

end FirstPrimes.OddPowerSum
