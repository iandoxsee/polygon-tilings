import FourierFilter

/-! Pole isolation and denominator safety for the offsets in (6),
§5 of split-four.md. Both arguments work in arbitrary characteristic.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.PoleOffset

open Finset FourierFilter

variable {K : Type*} [Field K] {N D : ℕ} [NeZero N] {z w : K}

/-- Each step in the offset has exactly its own prime order. -/
theorem step_primitive (hz : IsPrimitiveRoot z N) {p : ℕ} (hp : p ∈ N.primeFactors) :
    IsPrimitiveRoot (z ^ (N / p)) p := by
  obtain ⟨pr, dvd, hn⟩ := Nat.mem_primeFactors.mp hp
  have pos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) dvd) pr.pos
  have root := hz.pow_of_dvd pos.ne' (Nat.div_dvd_of_dvd dvd)
  rwa [Nat.div_div_self dvd hn] at root

/-- Raising to the product of all primes other than p isolates its step.
    That product cannot kill the p-step. -/
theorem offset_one (hz : IsPrimitiveRoot z N) {A : Finset ℕ}
    (sub : A ⊆ N.primeFactors) (eq : ∏ p ∈ A, z ^ (N / p) = 1) : A = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  let B := ∏ q ∈ A.erase p, q
  have prime := (Nat.mem_primeFactors.mp (sub hp)).1
  have cop : p.Coprime B := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨ne, hq'⟩ := mem_erase.mp hq
    exact (Nat.coprime_primes prime (Nat.mem_primeFactors.mp (sub hq')).1).mpr ne.symm
  have power : (∏ q ∈ A, z ^ (N / q)) ^ B = 1 := by rw [eq, one_pow]
  rw [← prod_pow, prod_eq_single_of_mem p hp] at power
  · exact prime.coprime_iff_not_dvd.mp cop
      (((step_primitive hz (sub hp)).pow_eq_one_iff_dvd B).mp power)
  · intro q hq ne
    exact ((step_primitive hz (sub hq)).pow_eq_one_iff_dvd B).mpr
      (dvd_prod_of_mem (fun i => i) (mem_erase.mpr ⟨ne, hq⟩))

/-- At the test pole w, precisely one divisor and one offset give unity. -/
theorem pole_iff (hz : IsPrimitiveRoot z N) (hw : IsPrimitiveRoot w D)
    (cop : Nat.Coprime N D) (hd : 0 < D) (A : Finset ℕ)
    (hA : A ∈ (repeated N).powerset) (d : ℕ) (hdiv : d ∈ D.divisors) :
    (w * ∏ p ∈ A, z ^ (N / p)) ^ d = 1 ↔ A = ∅ ∧ d = D := by
  have dvd : d ∣ D := by
    rw [Nat.mem_divisors, and_iff_left hd.ne'] at hdiv
    exact hdiv
  constructor
  · intro eq
    have kill : (∏ p ∈ A, z ^ (N / p)) ^ N = 1 := by
      rw [← prod_pow]
      apply prod_eq_one
      intro p _
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have power := congrArg (fun y : K => y ^ N) eq
    change ((w * ∏ p ∈ A, z ^ (N / p)) ^ d) ^ N = 1 ^ N at power
    rw [← pow_mul, mul_comm d, pow_mul, mul_pow, kill, mul_one, ← pow_mul, one_pow] at power
    have same := Nat.dvd_antisymm dvd (cop.symm.dvd_of_dvd_mul_left
      ((hw.pow_eq_one_iff_dvd _).mp power))
    refine ⟨?_, same⟩
    rw [same, mul_pow, hw.pow_eq_one, one_mul, ← prod_pow] at eq
    have swap (k : ℕ) : (z ^ k) ^ D = (z ^ D) ^ k := by rw [← pow_mul, mul_comm k, pow_mul]
    simp only [swap] at eq
    exact offset_one (hz.pow_of_coprime D cop.symm)
      ((mem_powerset.mp hA).trans (filter_subset _ _)) eq
  · rintro ⟨rfl, rfl⟩
    rw [prod_empty, mul_one, hw.pow_eq_one]

/-- All input points in (6) remain primitive after applying an offset. -/
theorem shifted_primitive (hz : IsPrimitiveRoot z N) (A : Finset ℕ)
    (hA : A ∈ (repeated N).powerset) (x : ZMod N) (hx : IsUnit x) :
    IsPrimitiveRoot (z ^ x.val * ∏ p ∈ A, z ^ (N / p)) N := by
  have sub := mem_powerset.mp hA
  have incl : repeated N ⊆ N.primeFactors := filter_subset _ _
  let y := x + ∑ p ∈ A, step x p
  have unit : IsUnit y := (corner_unit hx (sub.trans incl)).mpr sub
  have cop : y.val.Coprime N := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  have root : IsPrimitiveRoot (ch z y) N := hz.pow_of_coprime y.val cop
  have shift : ch z y = z ^ x.val * ∏ p ∈ A, z ^ (N / p) := by
    unfold y
    rw [ch_add hz, ch_sum hz]
    congr 1
    apply prod_congr rfl
    intro p hp
    have lt := Nat.div_lt_self (NeZero.pos N) (Nat.mem_primeFactors.mp (incl (sub hp))).1.one_lt
    rw [step, if_pos (mem_filter.mp (sub hp)).2, ch, ZMod.val_cast_of_lt lt]
  rwa [shift] at root

/-- At the inputs of (6) no factor of a denominator vanishes. -/
theorem safe (hz : IsPrimitiveRoot z N) (cop : Nat.Coprime N D) (hd : 0 < D)
    (A : Finset ℕ) (hA : A ∈ (repeated N).powerset) (d : ℕ) (hdiv : d ∈ D.divisors)
    (hn : 1 < N) (x : ZMod N) (hx : IsUnit x) :
    (z ^ x.val * ∏ p ∈ A, z ^ (N / p)) ^ d ≠ 1 := by
  have dvd : d ∣ D := by
    rw [Nat.mem_divisors, and_iff_left hd.ne'] at hdiv
    exact hdiv
  exact ((shifted_primitive hz A hA x hx).pow_of_coprime d
    (Nat.Coprime.coprime_dvd_left dvd cop.symm)).ne_one hn

#print axioms step_primitive
#print axioms offset_one
#print axioms pole_iff
#print axioms shifted_primitive
#print axioms safe

end FirstPrimes.PoleOffset
