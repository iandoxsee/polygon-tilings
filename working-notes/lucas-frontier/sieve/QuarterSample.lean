import FirstPrimes.QuarterObstruction

/-! Two finite steps for the midpoint at conductor 4m.
The arithmetic and the inclusion-exclusion reductions remain separate. -/
namespace QuarterSample
open Finset FirstPrimes.QuarterLaw FirstPrimes.QuarterObstruction
abbrev F := ZMod 2

/-- In the lift j=4y-m choose x=1+8t, so the correction counts
exactly the residues in the first quarter. -/
theorem lift_floor (m t y : ℤ) (hm : 0 < m) :
    (1+8*t)*(4*y-m)/(4*m) =
      (1+8*t)*y/m - 2*t - (if 4*((1+8*t)*y % m) < m then 1 else 0) := by
  have lo := Int.emod_nonneg ((1+8*t)*y) hm.ne'
  have hi := Int.emod_lt_of_pos ((1+8*t)*y) hm
  have h := Int.emod_add_mul_ediv ((1+8*t)*y) m
  apply (Int.ediv_eq_iff_of_pos (by omega : 0 < 4*m)).mpr
  split <;> constructor <;> nlinarith

section
variable {G : Type*} [CommGroup G] [Fintype G]

def corr (A B : G → F) (z : G) := ∑ i : G, A i * B (z*i)
def rows (d : ℕ) (f : ℕ → G) (A B : G → F) (z : G) :=
  ∑ w ∈ d.divisors, corr A B (z * f w)

theorem turn (A B : G → F) (z : G) : corr A B z = corr B A z⁻¹ := by
  apply Fintype.sum_equiv (Equiv.mulLeft z)
  intro i
  change A i * B (z*i) = B (z*i) * A (z⁻¹*(z*i))
  rw [inv_mul_cancel_left,mul_comm]

/-- The effect of transposition at gcd d is to invert the multiplier
and to exchange each divisor w with d/w. -/
theorem transpose (d : ℕ) (f : ℕ → G) (A B : G → F)
    (hf : ∀ w ∈ d.divisors, f w * f (d/w) = f d) (z : G) :
    rows d f A B z = rows d f B A (z*f d)⁻¹ := by
  unfold rows
  rw [← Nat.sum_div_divisors d (fun w => corr B A ((z*f d)⁻¹ * f w))]
  refine sum_congr rfl fun w hw => ?_
  rw [turn,← hf w hw,← mul_assoc,mul_inv_rev (z * f w) (f (d/w)),mul_comm (f (d/w))⁻¹, mul_assoc,
    inv_mul_cancel, mul_one]

theorem transpose_constant (d : ℕ) (f : ℕ → G) (A B : G → F)
    (hf : ∀ w ∈ d.divisors, f w * f (d/w) = f d)
    (flat : ∀ z, rows d f A B z = rows d f A B 1) (z : G) :
    rows d f B A z = rows d f B A 1 := by
  rw [transpose d f B A hf,transpose d f B A hf 1, flat,flat ((1*f d)⁻¹)]
end

variable {h : ℕ} [NeZero h]
def scale (h : ℕ) (w : ℕ) : (ZMod h)ˣ :=
  if hw : w.Coprime h then ZMod.unitOfCoprime w hw else 1
def half (y : (ZMod h)ˣ) : F := if 2*(y.val.val) < h then 1 else 0
def quarter (y : (ZMod h)ˣ) : F := if 4*(y.val.val) < h then 1 else 0

omit [NeZero h] in
theorem scale_pair {d : ℕ} (cd : d.Coprime h) (w : ℕ) (hw : w ∈ d.divisors) :
    scale h w * scale h (d/w) = scale h d := by
  have wd := (Nat.mem_divisors.mp hw).1
  have a := cd.coprime_dvd_left wd
  have b := cd.coprime_dvd_left (Nat.div_dvd_of_dvd wd)
  simp only [scale, dif_pos a, dif_pos b, dif_pos cd]
  apply Units.ext
  change (w : ZMod h) * ((d/w : ℕ) : ZMod h) = (d : ZMod h)
  rw [← Nat.cast_mul,Nat.mul_div_cancel' wd]

/-- If the upper quarter reduces on each gcd class to a translated
transposed row, the original rows cannot all be constant. -/
theorem obstruction {m : ℕ} (hm : 0 < m) (odd : Odd m) (sf : Squarefree m)
    (size : 2 ≤ m.primeFactors.card)
    (reduce : ∀ d h : ℕ, ∀ [NeZero h], d*h=m → h>1 →
       ∃ c : F, ∀ a : ℤ, Odd a → a.natAbs.gcd m = d →
          ∃ z : (ZMod h)ˣ, upper m a =
            c + rows d (scale h) quarter half z) :
    ¬ ∀ d h : ℕ, ∀ [NeZero h], d*h=m → h>1 →
       ∀ z, rows d (scale h) half quarter z = rows d (scale h) half quarter 1 := by
  intro flat
  have invariant (a b : ℤ) (oa : Odd a) (ob : Odd b) (na : ¬ (m:ℤ) ∣ a)
      (eq : a.natAbs.gcd m = b.natAbs.gcd m) : upper m a = upper m b := by
    let d := a.natAbs.gcd m
    let h := m / d
    have he : d*h = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hp : 1 < h := by
      by_contra! e
      have t : h = 1 := by
        have : h ≠ 0 := fun hz => by rw [hz,mul_zero] at he; omega
        exact Nat.le_antisymm e (Nat.one_le_iff_ne_zero.mpr this)
      rw [t,mul_one] at he
      exact na (Int.natCast_dvd.mpr (he ▸ Nat.gcd_dvd_left a.natAbs m : m ∣ a.natAbs))
    letI : NeZero h := ⟨by omega⟩
    have cop := Nat.coprime_of_squarefree_mul (show Squarefree (d*h) by rw [he]; exact sf)
    obtain ⟨c,r⟩ := reduce d h he hp
    obtain ⟨z,hz⟩ := r a oa rfl
    obtain ⟨w,hw⟩ := r b ob eq.symm
    have ok := transpose_constant d (scale h) half quarter (scale_pair cop) (flat d h he hp)
    rw [hz,hw,ok z,ok w]
  apply impossible hm odd sf size
  intro u ou cu a b oa ob na nb eq
  have aux : ¬ (m:ℤ) ∣ u*a := by rw [mul_comm];exact FirstPrimes.SineUnit.nondiv na cu
  have same := invariant (u*a) (u*b) (ou.mul oa) (ou.mul ob) aux (by
    rw [Int.natAbs_mul,Int.natAbs_mul,cu.gcd_mul_left_cancel,cu.gcd_mul_left_cancel,eq])
  rw [same,invariant a b oa ob na eq]

#print axioms lift_floor
#print axioms obstruction
end QuarterSample
