import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Two

/-! The power-of-two estimates in §6 of split-four.md.

Rather than invoke a determinant, sample the odd arguments and project
onto one primitive frequency. The ratio of two different frequencies
has nontrivial square in characteristic two. A geometric sum thus kills
every other frequency, including the cubed frequencies in (9).

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.LargeTwo
open Finset
variable {K : Type*} [Field K] [CharP K 2] {M N E : ℕ} {z t : K}

/-- Project onto z over a full period of odd arguments. -/
def probe (M : ℕ) (z : K) (w : ℕ → K) : K :=
  ∑ i ∈ range M, w (2*i+1) / z^(2*i+1)

omit [CharP K 2] in
theorem probe_add (M : ℕ) (z : K) (u v : ℕ → K) :
    probe M z (fun h => u h + v h) = probe M z u + probe M z v := by
  simp only [probe, add_div, sum_add_distrib]

omit [CharP K 2] in
theorem probe_sum (M : ℕ) (z : K) (S : Finset K) (F : K → ℕ → K) :
    probe M z (fun h => ∑ x ∈ S, F x h) = ∑ x ∈ S, probe M z (F x) := by
  simp only [probe, div_eq_mul_inv, sum_mul]
  rw [sum_comm]

theorem probe_off (hz : IsPrimitiveRoot z M) (hM : 1 < M)
    (ht : t^M = 1) (ne : t ≠ z) (c : K) :
    probe M z (fun h => c * t^h) = 0 := by
  have nz := hz.ne_zero (by omega)
  have nt : (t/z)^2 ≠ 1 := by
    intro eq
    have same := sq_eq_sq_iff_eq_or_eq_neg.mp (eq.trans (one_pow 2).symm)
    rw [CharTwo.neg_eq, or_self, div_eq_one_iff_eq nz] at same
    exact ne same
  have kill : ∑ i ∈ range M, ((t/z)^2)^i = 0 := by
    have id := geom_sum_mul ((t/z)^2) M
    rw [← pow_mul, pow_mul', div_pow t z M, ht, hz.pow_eq_one, div_one, one_pow, sub_self] at id
    exact (mul_eq_zero.mp id).resolve_right (sub_ne_zero.mpr nt)
  simp only [probe, mul_div_assoc, ← div_pow]
  simp only [pow_add, pow_mul, pow_one,
    ← mul_sum, ← sum_mul]
  rw [kill, zero_mul, mul_zero]

theorem probe_const (hz : IsPrimitiveRoot z M) (hM : 1 < M)
    {w : ℕ → K} {C : K} (heq : ∀ h, Odd h → h < 2*M → w h = C) :
    probe M z w = 0 := by
  refine Eq.trans ?_ (probe_off hz hM (one_pow M) (Ne.symm (hz.ne_one hM)) C)
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  dsimp only
  rw [heq _ ⟨i,rfl⟩ (by omega),one_pow,mul_one]

omit [CharP K 2] in
theorem probe_self (hz : IsPrimitiveRoot z M) (hM : 1 < M) (c : K) :
    probe M z (fun h => c*z^h) = M * c := by
  have nz := hz.ne_zero (by omega)
  simp [probe, nz]

/-- A primitive frequency can be detected regardless of the other coefficients. -/
theorem probe_primitive (hz : IsPrimitiveRoot z M) (hM : 1 < M) (a : K → K) :
    probe M z (fun h => ∑ t ∈ primitiveRoots M K, a t * t^h) = M * a z := by
  have mp := mem_primitiveRoots (R:=K) (ζ:=z) (show 0 < M by omega)
  rw [probe_sum M z _ (fun t h => a t * t^h),
    sum_eq_single_of_mem z (mp.mpr hz),probe_self hz hM]
  intro t ht ne
  exact probe_off hz hM ((mem_primitiveRoots (by omega)).mp ht).pow_eq_one ne _

/-- When three divides M, no cubed M-th root can equal z. -/
theorem probe_cubes (hz : IsPrimitiveRoot z M) (hM : 1 < M) (div : 3 ∣ M)
    (a : K → K) :
    probe M z (fun h => ∑ t ∈ primitiveRoots M K, a t * t^(3*h)) = 0 := by
  rw [probe_sum M z _ (fun t h => a t * t^(3*h))]
  apply sum_eq_zero
  intro t ht
  have pt := ((mem_primitiveRoots (by omega)).mp ht).pow_eq_one
  have ne : t^3 ≠ z := by
    intro eq
    have dz : z ^ (M/3) = 1 := by rw [← eq, ← pow_mul, Nat.mul_div_cancel' div,pt]
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd (by omega) div) (by decide))
      (Nat.div_lt_self (by omega) (by decide : 1 < 3)) ((hz.pow_eq_one_iff_dvd _).mp dz)
  simp only [pow_mul]
  exact probe_off hz hM (by rw [← pow_mul, pow_mul', pt, one_pow]) ne _

theorem denom_ne (hz : IsPrimitiveRoot z M) (hM : 1 < M)
    (cop : M.Coprime E) : 1 + z^E ≠ 0 := by
  rw [Ne, CharTwo.add_eq_zero, eq_comm, hz.pow_eq_one_iff_dvd]
  exact fun d => hM.ne' (cop.eq_one_of_dvd d)

omit [CharP K 2] in
theorem half_square (hz : IsPrimitiveRoot z M) (odd : Odd M) (d : ℕ) :
    (z ^ (d * ((M+1)/2)))^2 = z^d := by
  have e : (M+1)/2*2 = M+1 := by
    rw [Nat.odd_iff] at odd
    omega
  rw [← pow_mul, mul_assoc, e, pow_mul', pow_succ, hz.pow_eq_one, one_mul]

/-- First weight in (8), with the half exponent interpreted modulo M. -/
def weight (M N E : ℕ) (t : K) :=
  (t^(M/N) + t^((M/N) * ((M+1)/2))) / (1+t^E)

theorem weight_ne (hz : IsPrimitiveRoot z M) (odd : Odd M) (hM : 1 < M)
    (hN : 1 < N) (div : N ∣ M) (cop : M.Coprime E) : weight M N E z ≠ 0 := by
  apply div_ne_zero _ (denom_ne hz hM cop)
  rw [Ne, CharTwo.add_eq_zero]
  intro eq
  have sq := half_square hz odd (M/N)
  rw [← eq,pow_two] at sq
  have one := (mul_eq_left₀ (pow_ne_zero _ (hz.ne_zero (by omega)))).mp sq
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd (by omega) div) (by omega))
    (Nat.div_lt_self (by omega) hN) ((hz.pow_eq_one_iff_dvd _).mp one)

theorem card_ne (K : Type*) [Field K] [CharP K 2] (odd : Odd M) : (M : K) ≠ 0 :=
  mt (CharP.cast_eq_zero_iff K 2 M).mp odd.not_two_dvd_nat

/-- Equation (8) cannot hold once the odd samples cover a full period. -/
theorem bound_two (hz : IsPrimitiveRoot z M) (odd : Odd M)
    (hN : 1 < N) (div : N ∣ M) {b : ℕ} (power : E = 2^b) {C : K}
    (constant : ∀ k, Odd k → k < E →
      ∑ t ∈ primitiveRoots M K, weight M N E t * t^k = C) :
    E < 2*M := by
  have hM : 1 < M := by
    have nz := Nat.odd_iff.mp odd
    exact lt_of_lt_of_le hN (Nat.le_of_dvd (by omega) div)
  have cop : M.Coprime E := power.symm ▸ (Nat.coprime_two_right.mpr odd).pow_right b
  by_contra! ge
  have zero := probe_const hz hM
    (w := fun h => ∑ t ∈ primitiveRoots M K, weight M N E t * t^h)
    (fun k hk lt => constant k hk (lt.trans_le ge))
  rw [probe_primitive hz hM] at zero
  exact mul_ne_zero (card_ne K odd) (weight_ne hz odd hM hN div cop) zero

/-- Equation (9). -/
noncomputable def g (M E : ℕ) (K : Type*) [Field K] (k : ℕ) : K :=
  ∑ t ∈ primitiveRoots M K, t^k / (1+t^E)

noncomputable def third (E k : ℕ) : ℕ := ((3 : ZMod E)⁻¹ * (k : ZMod E)).val

theorem third_triple {h : ℕ} (cop : Nat.Coprime 3 E) (lt : h < E) :
    third E (3*h) = h := by
  have u := (ZMod.isUnit_iff_coprime 3 E).mpr cop
  unfold third
  rw [Nat.cast_mul,Nat.cast_ofNat] at *
  rw [← mul_assoc, ZMod.inv_mul_of_unit _ u, one_mul,ZMod.val_cast_of_lt lt]

/-- For 3∣M the cubed terms disappear and the original terms survive. -/
theorem probe_pair (hz : IsPrimitiveRoot z M) (hM : 1 < M)
    (div : 3 ∣ M) (E : ℕ) :
    probe M z (fun h => g M E K (3*h) + g M E K h) =
      (M : K) * (1+z^E)⁻¹ := by
  simp only [g,div_eq_mul_inv,mul_comm _ (_ : K)⁻¹]
  rw [probe_add, probe_cubes hz hM div (fun t => (1+t^E)⁻¹),
    probe_primitive hz hM (fun t => (1+t^E)⁻¹),zero_add,mul_comm]

/-- Equation (9) tested at k = 3 h for h odd and h < 2 M. -/
theorem bound_six (hz : IsPrimitiveRoot z M) (odd : Odd M)
    (div : 3 ∣ M) {b : ℕ} (power : E = 2^b) {C : K}
    (constant : ∀ k, Odd k → k < E →
      g M E K k + g M E K (third E k) = C) :
    E < 6*M := by
  have hM : 1 < M := by
    have nz := Nat.odd_iff.mp odd
    exact lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_of_dvd (by omega) div)
  have cop : M.Coprime E := power.symm ▸ (Nat.coprime_two_right.mpr odd).pow_right b
  have c3 : Nat.Coprime 3 E := power.symm ▸ (show Nat.Coprime 3 2 by decide).pow_right b
  by_contra! ge
  have zero : probe M z (fun h => g M E K (3*h) + g M E K h) = 0 := by
    apply probe_const hz hM (C := C)
    intro h oh lh
    have eq := constant _ ((show Odd 3 from ⟨1,rfl⟩).mul oh) (by omega)
    rwa [third_triple c3 (by omega : h < E)] at eq
  rw [probe_pair hz hM div] at zero
  exact mul_ne_zero (card_ne K odd) (inv_ne_zero (denom_ne hz hM cop)) zero

/-- Combine the two monomial contributions when the exponent of two in Q is three. -/
theorem combine (hz : IsPrimitiveRoot z M) (hM : 1 < M)
    (cop : M.Coprime E) (k : ℕ) :
    (z^k + z^(k+E))/(1+z^(2*E)) = z^k/(1+z^E) := by
  have den := denom_ne hz hM cop
  rw [pow_add]
  have num : z^k + z^k*z^E = z^k*(1+z^E) := by rw [mul_add, mul_one]
  have sq : 1+z^(2*E) = (1+z^E)^2 := by rw [CharTwo.add_sq,one_pow,pow_mul']
  rw [num,sq,pow_two,mul_div_mul_right _ _ den]

/-- Reindex the second part of (5) by squaring primitive roots.
The half exponent is an ordinary natural power. -/
theorem relabel (K : Type*) [Field K] [CharP K 2] (odd : Odd M)
    (N E k : ℕ) :
    (∑ t ∈ primitiveRoots M K,
      t^(M/N) * (t^k/(1+t^E) + (t^2)^k/(1+(t^2)^E))) =
    ∑ t ∈ primitiveRoots M K, weight M N E t * t^k := by
  have pos : 0 < M := by have := Nat.odd_iff.mp odd; omega
  have halfCop : ((M+1)/2).Coprime M := by
    have d : (M+1)/2 ∣ M+1 := ⟨2, by have := Nat.odd_iff.mp odd; omega⟩
    exact Nat.Coprime.of_dvd_left d (by simp)
  have shape (t : K) :
      weight M N E t * t^k =
        t^(M/N) * (t^k/(1+t^E)) +
        t^((M/N)*((M+1)/2)) * (t^k/(1+t^E)) := by
    rw [weight, ← add_mul, div_mul_eq_mul_div, mul_div_assoc]
  simp only [shape, mul_add, sum_add_distrib]
  congr 1
  refine sum_bij (fun t _ => t^2) ?_ ?_ ?_ ?_
  · intro t ht
    exact (mem_primitiveRoots pos).mpr (((mem_primitiveRoots pos).mp ht).pow_of_coprime 2
      (Nat.coprime_two_left.mpr odd))
  · intro t _ u _ eq
    simpa only [CharTwo.neg_eq, or_self] using sq_eq_sq_iff_eq_or_eq_neg.mp eq
  · intro t ht
    have pt := (mem_primitiveRoots pos).mp ht
    refine ⟨t^((M+1)/2), (mem_primitiveRoots pos).mpr (pt.pow_of_coprime _ halfCop), ?_⟩
    simpa only [one_mul,pow_one] using half_square pt odd 1
  · intro t ht
    have eq : (t^2)^((M/N)*((M+1)/2)) = t^(M/N) := by
      rw [← pow_mul, pow_mul', half_square ((mem_primitiveRoots pos).mp ht) odd]
    rw [eq]

/-- The estimate before relabeling, with the j = 1 contribution from (5). -/
theorem bound_two_raw (hz : IsPrimitiveRoot z M) (odd : Odd M)
    (hN : 1 < N) (div : N ∣ M) {b : ℕ} (power : E = 2^b) {C : K}
    (constant : ∀ k, Odd k → k < E →
      ∑ t ∈ primitiveRoots M K,
        t^(M/N) * (t^k/(1+t^E) + (t^2)^k/(1+(t^2)^E)) = C) :
    E < 2*M := by
  apply bound_two hz odd hN div power (C := C)
  intro k ok lk
  rw [← relabel K odd, constant k ok lk]

/-- The large-N input to the final index estimate. The case a < 3
is automatic for N > 1. The frequency hypotheses are used only for
a ≥ 3. For the application take M = N D with D dividing D₀. -/
theorem large {a D₀ : ℕ} (hz : IsPrimitiveRoot z M) (odd : Odd M)
    (div : N ∣ M) (upper : M ≤ N*D₀) {b : ℕ} (power : E = 2^b)
    (dyadic : 3 ≤ a → 2^a ≤ 2*E)
    (test : 3 ≤ a → 1 < N → ∃ C : K, ∀ k, Odd k → k < E →
      ∑ t ∈ primitiveRoots M K,
        t^(M/N) * (t^k/(1+t^E) + (t^2)^k/(1+(t^2)^E)) = C)
    (hN : 1 < N) : 2^a < 4*N*D₀ := by
  rw [mul_assoc]
  by_cases ha : 3 ≤ a
  · obtain ⟨C,constant⟩ := test ha hN
    have est := bound_two_raw hz odd hN div power constant
    have scale := dyadic ha
    omega
  · have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : a < 3)
    have pos := Nat.odd_iff.mp odd
    have le := Nat.le_of_dvd (by omega : 0 < M) div
    omega

/-- The N = 1 input. For the application take M = lcm(3,D₀). -/
theorem small {a D₀ : ℕ} (hz : IsPrimitiveRoot z M) (odd : Odd M)
    (div : 3 ∣ M) (upper : M ≤ 3*D₀) {b : ℕ} (power : E = 2^b)
    (dyadic : 3 ≤ a → 2^a ≤ 2*E)
    (test : 3 ≤ a → N = 1 → ∃ C : K, ∀ k, Odd k → k < E →
      g M E K k + g M E K (third E k) = C)
    (hN : N = 1) : 2^a < 36*D₀ := by
  by_cases ha : 3 ≤ a
  · obtain ⟨C,constant⟩ := test ha hN
    have est := bound_six hz odd div power constant
    have scale := dyadic ha
    omega
  · have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : a < 3)
    have pos := Nat.odd_iff.mp odd
    omega

#print axioms probe_off
#print axioms probe_primitive
#print axioms probe_cubes
#print axioms denom_ne
#print axioms weight_ne
#print axioms bound_two
#print axioms third_triple
#print axioms probe_pair
#print axioms bound_six
#print axioms combine
#print axioms relabel
#print axioms bound_two_raw
#print axioms large
#print axioms small

end FirstPrimes.LargeTwo
