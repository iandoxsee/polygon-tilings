import NormalEuler
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Clearing denominators by q^n n! leaves a geometric sequence modulo q. -/
namespace FirstPrimes.Normal
open PowerSeries Finset
noncomputable section

/-- Rational x is an integer with residue r. -/
def Reduces {q : ℕ} (x : ℚ) (r : ZMod q) : Prop :=
  ∃ z : ℤ, (z:ℚ)=x ∧ (z:ZMod q)=r

namespace Reduces
variable {q : ℕ} {x y : ℚ} {r s : ZMod q}

theorem add (hx : Reduces x r) (hy : Reduces y s) : Reduces (x+y) (r+s) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u+v,Int.cast_add _ _,Int.cast_add _ _⟩

theorem scale (z : ℤ) (hx : Reduces x r) : Reduces (z*x) ((z:ZMod q)*r) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨z*u,Int.cast_mul _ _,Int.cast_mul _ _⟩

theorem sum {S : Finset ℕ} {a : ℕ → ℚ} {c : ℕ → ZMod q}
    (h : ∀ j∈S, Reduces (a j) (c j)) :
    Reduces (∑ j ∈ S, a j) (∑ j ∈ S, c j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert j S hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (h j (mem_insert_self _ _)).add
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem extract (h : Reduces x r) : (x.num:ℚ)=x ∧ (x.num:ZMod q)=r := by
  obtain ⟨z,rfl,rfl⟩ := h
  rw [Rat.num_intCast]
  exact ⟨rfl,rfl⟩
end Reduces

def D (q n : ℕ) := q^n * n.factorial
theorem D_pos (q n : ℕ) (hq : 0<q) : 0<D q n :=
  Nat.mul_pos (pow_pos hq _) (Nat.factorial_pos n)

theorem D_succ (q n : ℕ) : (D q (n+1):ℚ) = (D q n:ℚ) * (q*((n:ℚ)+1)) := by
  unfold D
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  ring

theorem D_split (q n j : ℕ) (hj : j ≤ n) :
    D q n = q^j * n.descFactorial j * D q (n-j) := by
  unfold D
  rw [← Nat.factorial_mul_descFactorial hj,show q^n=q^j*q^(n-j) by
    rw [← pow_add,Nat.add_sub_of_le hj]]
  ring

def scaled (q : ℕ) (f : Series) (n : ℕ) : ℚ := D q n * coeff n f

def multiplier (F : Integral) (p q n j : ℕ) : ℤ :=
  ↑(q^j * n.descFactorial j) * weight F p q (n+1) (j+1)

theorem scaled_recurrence (F : Integral) (f : Series) (p q n : ℕ)
    (hu : coeff 0 F = 1) (he : f^q=(liftSeries F)^p) :
    scaled q f (n+1) =
      ∑ j ∈ range (n+1), (multiplier F p q n j:ℚ) * scaled q f (n-j) := by
  rw [scaled,D_succ,mul_assoc,recurrence _ _ _ _ _ hu he,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [D_split q n j (by omega),scaled,multiplier]
  push_cast
  ring

def slope (F : Integral) (p q : ℕ) : ZMod q := (p:ZMod q) * (coeff 1 F:ℤ)

theorem first_multiplier (F : Integral) (p q n : ℕ) :
    (multiplier F p q n 0 : ZMod q) = slope F p q := by
  unfold multiplier weight slope
  simp

theorem later_multiplier (F : Integral) (p q n j : ℕ) (hj : j≠0) :
    (multiplier F p q n j : ZMod q) = 0 := by
  unfold multiplier
  push_cast
  rw [ZMod.natCast_self,zero_pow hj,zero_mul,zero_mul]

/-- The first multiplier has residue p F₁ and every other one vanishes.
This argument works modulo the entire denominator q. -/
theorem scaled_residue (F : Integral) (f : Series) (p q : ℕ)
    (hu : coeff 0 F = 1) (h0 : coeff 0 f = 1) (he : f^q=(liftSeries F)^p) (n : ℕ) :
    Reduces (scaled q f n) ((slope F p q)^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨1,by simp [scaled,D,h0],by simp⟩
    | succ n =>
      rw [scaled_recurrence _ _ _ _ _ hu he]
      let t (j : ℕ) := (multiplier F p q n j : ZMod q) * slope F p q ^ (n-j)
      have hs : ∑ j ∈ range (n+1), t j = slope F p q ^ (n+1) := by
        rw [sum_eq_single_of_mem 0 (by simp)]
        · unfold t
          rw [first_multiplier,Nat.sub_zero,pow_succ']
        · intro j _ hj
          unfold t
          rw [later_multiplier _ _ _ _ _ hj,zero_mul]
      rw [← hs]
      apply Reduces.sum
      intro j _
      exact Reduces.scale _ (ih (n-j) (by omega))

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.scaled_recurrence
#print axioms FirstPrimes.Normal.scaled_residue
