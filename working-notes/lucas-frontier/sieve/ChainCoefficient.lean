import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Isolate the coefficient of the joint test in the path argument.
Ian Doxsee used Astra 6.3 extensively in this research. -/
namespace FirstPrimes.ChainCoefficient

variable {ι : Type*} [DecidableEq ι]

/-- In the lowest degree product, a squarefree external monomial and a
squarefree term of the sign polynomial cannot suffer a second contribution.
The square has even exponents. The fourth-power shift adds four in one slot. -/
theorem unique [Fintype ι] (r t : ι) (a b u v : ι → ℕ)
    (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (deg : ∑ i, b i ≤ ∑ i, v i)
    (eq : ∀ i, 2 * a i + b i + (if i = r then 4 else 0) =
              2 * u i + v i + (if i = t then 4 else 0)) :
    b = v ∧ r = t ∧ a = u := by
  have h : ∀ i, v i ≤ b i := by
    intro i
    have e := eq i
    have := hv i
    split_ifs at e <;> omega
  have eb : b = v := by
    funext i
    by_contra ne
    have hh := Finset.sum_lt_sum (s := Finset.univ)
      (f := v) (g := b) (fun j _ => h j)
      ⟨i,Finset.mem_univ i,lt_of_le_of_ne (h i) (Ne.symm ne)⟩
    exact (not_lt_of_ge deg) hh
  subst b
  have et : r = t := by
    by_contra neq
    have e := eq r
    rw [if_pos (show r = r from rfl), if_neg neq] at e
    have := hu r
    omega
  subst r
  refine ⟨rfl,rfl,?_⟩
  funext i
  have := eq i
  omega

/-- Projecting away the last prime gives the adjacent coefficient
times its Legendre bit. In a path the predecessor is the only neighbor. -/
theorem path (E : ℕ → ℕ → ZMod 2) (edge : ℕ → ℕ → ZMod 2)
    (init : E 0 0 = 1)
    (chain : ∀ n i, i ≤ n → edge (n+1) i = if i = n then 1 else 0)
    (norm : ∀ n, E (n+1) (n+1) =
      ∑ i ∈ Finset.range (n+1), edge (n+1) i * E n i)
    (n : ℕ) : E n n = 1 := by
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [norm, Finset.sum_eq_single n]
    · rw [chain n n le_rfl, if_pos rfl, one_mul, ih]
    · intro i hi ne
      rw [chain n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), if_neg ne, zero_mul]
    · simp

#print axioms unique
#print axioms path
end FirstPrimes.ChainCoefficient
