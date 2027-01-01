module
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import OAI.NumberTheory.ABC.Rational.Probe
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Local checks for the two reduced parameter sets in audit-effective-height.md.
   The statements use the actual multiplicity quota of openai/math at
   a2bbc6fd79ca59f967fa6599169d1e688ca75185. -/
public section
namespace LucasTail.Reduced
open OAI.NumberTheory.ABC.Rational Real

theorem lengths :
    40 ≤ (1/100 : ℝ) * log (2 ^ (5800 : ℕ)) ∧
    40 ≤ (1/140 : ℝ) * log (2 ^ (8192 : ℕ)) := by
  rw [log_pow, log_pow]
  push_cast
  constructor <;> linarith only [Real.log_two_gt_d9]

theorem floorLoss {s T J : ℕ}
    (hs : (1000:ℝ) ≤ s) (ht : (1000000:ℝ) ≤ T)
    (hJ : J = ⌊(1 / (s:ℝ)^3) * T⌋₊) :
    3 * (J : ℝ) + 1 ≤ (T : ℝ)/100000 := by
  have hs' : (1000000000:ℝ) ≤ (s:ℝ)^3 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs 3)
  have h := mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by norm_num) hs') (Nat.cast_nonneg (α := ℝ) T)
  rw [hJ]
  linarith only [(Nat.floor_le (by positivity : 0 ≤ (1 / (s:ℝ)^3) * T)).trans h, ht]

theorem quotaLB {E T J : ℕ} (eps : ℝ) (x : Fin E)
    (loss : 3 * (J : ℝ) + 1 ≤ (T:ℝ)/100000) :
    (T:ℝ) * ((1/2 - 2*eps) * powIdx x - 1/2 - 1/100000) ≤
      ((quota' eps T J x - J : ℕ) : ℝ) := by
  have hu : (quota eps T x : ℝ) ≤ ((quota' eps T J x - J : ℕ):ℝ) + 3 * J := by
    exact_mod_cast (by unfold quota'; omega : quota eps T x ≤ quota' eps T J x - J + 3 * J)
  unfold quota at hu
  linear_combination hu + loss + (Nat.lt_floor_add_one ((T : ℝ) *
    (((powIdx x : ℝ) - 1) / 2 - 2 * eps * powIdx x))).le

theorem lucasQuota {T J : ℕ} {x y : Fin 300} (hx : powIdx x = 300) (hy : powIdx y = 2)
    (loss : 3 * (J : ℝ) + 1 ≤ (T:ℝ)/100000) :
    0.478 * 300 * T ≤ ((quota' (1/100) T J x - J : ℕ):ℝ) ∧
    0.458 * T ≤ ((quota' (1/100) T J y - J : ℕ):ℝ) := by
  have u := quotaLB (1/100) x loss
  have v := quotaLB (1/100) y loss
  rw [hx] at u
  rw [hy] at v
  push_cast at u v
  constructor <;> linarith only [u, v, Nat.cast_nonneg (α := ℝ) T]

/-- The same lower bound on each exponent suffices both at e = 420 and
    after using the grouping loss of 1/420 at finite places. -/
theorem generalQuota {T J : ℕ} (x : Fin 420)
    (loss : 3 * (J : ℝ) + 1 ≤ (T:ℝ)/100000) :
    (T:ℝ) * ((0.4845 + 1/840) * powIdx x - 1/2) ≤
      ((quota' (1/140) T J x - J : ℕ) : ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (quotaLB (1/140) x loss)
  have pos : (1:ℝ) ≤ powIdx x := by exact_mod_cast powIdx_pos x
  linarith only [pos]

theorem generalSaving {H R M A B : ℝ} (pos : 0 < H) (rad : R ≤ 0.90*H)
    (arch : A ≤ 1.002*H-0.4845*(3*(H+1)-M)) (fin : 0.4845*M-R/2 ≤ B) :
    A - B < -H/1000 := by linarith

/-- A and B are respectively the archimedean cost and finite saving, divided by T.
    M is the sum of the normalized log norms of the two root powers.
    N and R are the third entry's normalized log norm and log radical.
    The loss 0.001 H covers the two dropped remainders. -/
theorem lucasSaving {H R M N w A B : ℝ} (pos : 0 < H) (rad : R ≤ 0.52*H)
    (pairs : N-R ≤ 2*w)
    (arch : A ≤ 1.002*H-0.478*(2*(H+1)-M)-0.229*(H+1-N))
    (fin : 0.478*M-0.001*H+0.458*w ≤ B) :
    A - B < -H/16 := by linarith

/-- Clear one square part of (a) using an element v of its complementary
    integral ideal J. The norm of the excess ideal C is the clearing factor. -/
theorem squarePart {S : Type} [CommRing S] [IsDedekindDomain S] [Infinite S]
    {a v : S} (ha : a ≠ 0) {I J : Ideal S}
    (prod : Ideal.span {a} = I * J) (sub : J ≤ I) (hv : v ∈ J) :
    ∃ (C : Ideal S) (z y : S), Ideal.span {v} = J*C ∧
      a*z = v^2 ∧ y ∈ I ∧ v*y = (C.absNorm:S)*a ∧
      z*y^2 = (C.absNorm:S)^2 * a := by
  have hspan : Ideal.span {v} ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  obtain ⟨C,hC⟩ := Ideal.dvd_iff_le.mpr hspan
  have hsq : v ^ 2 ∈ Ideal.span {a} := by
    rw [prod, sq]
    exact Ideal.mul_mem_mul (sub hv) hv
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hsq
  have hr : (C.absNorm:S) * a ∈ Ideal.span {v} * I := by
    rw [hC, show J*C*I = C*(I*J) by ring, ← prod]
    exact Ideal.mul_mem_mul C.absNorm_mem (Ideal.subset_span (by simp))
  obtain ⟨y,hy,he⟩ := Ideal.mem_span_singleton_mul.mp hr
  refine ⟨C,z,y,hC,hz.symm,hy,he,mul_left_cancel₀ ha ?_⟩
  rw [← mul_assoc, ← hz, ← mul_pow, he]
  ring

/-- Cancellation at a small conjugate. All variables except d denote logs.
    The sum defining the norm includes conjugates with their multiplicities. -/
theorem conjugate {ι : Type} [Fintype ι] {a v : ι → ℝ} {W L r y z : ℝ} (i : ι)
    (small : ∀ j, v j ≤ (a j + W)/2 + L)
    (norm : r = ∑ j, (v j - (a j + W)/2))
    (prod : a i + z = 2 * v i) (div : v i + y = r + a i) :
    z ≤ W+2*L ∧ y ≤ (a i-W)/2 + ((Fintype.card ι : ℝ)-1)*L := by
  classical
  refine ⟨by linarith only [small i, prod], ?_⟩
  let err (j : ι) := v j - (a j + W)/2
  have sum : ∑ j ∈ Finset.univ.erase i, err j ≤ ∑ _j ∈ Finset.univ.erase i, L :=
    Finset.sum_le_sum (fun j _ => by dsimp [err]; linarith only [small j])
  rw [Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one] at sum
  have t : (∑ j ∈ Finset.univ.erase i, err j) + err i = r :=
    (Finset.sum_erase_add _ err (Finset.mem_univ i)).trans norm.symm
  have h : err i = v i - (a i + W)/2 := rfl
  linarith only [sum, t, h, div]

/-- The largest weighted deficit accounts for all but a bounded amount
    at a place, even when the smaller coefficient belongs to the third block. -/
theorem deficits {a b c : ℝ}
    (hc : 0 ≤ c)
    (two : a+b ≤ 4 ∨ b+c ≤ 4 ∨ a+c ≤ 4) :
    0.478*(a+b) + 0.229*c ≤ max (max (0.478*a) (0.478*b)) (0.229*c) + 2 := by
  rcases two with hab | hbc | hac
  · linarith only [hab, le_max_right (max (0.478*a) (0.478*b)) (0.229*c)]
  · have t := (le_max_left (0.478*a) (0.478*b)).trans (le_max_left _ (0.229*c))
    linarith only [t,hbc,hc]
  · have t := (le_max_right (0.478*a) (0.478*b)).trans (le_max_left _ (0.229*c))
    linarith only [t,hac,hc]

#print axioms conjugate
#print axioms deficits
#print axioms squarePart
#print axioms lengths
#print axioms floorLoss
#print axioms quotaLB
#print axioms lucasQuota
#print axioms generalQuota
#print axioms generalSaving
#print axioms lucasSaving
end LucasTail.Reduced
