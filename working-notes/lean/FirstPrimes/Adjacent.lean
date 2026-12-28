import Mathlib.Data.ZMod.Basic

/-! The affine translation argument in Fibonacci VII §3. -/
namespace FirstPrimes.Adjacent
abbrev Bit := ZMod 2

/-- Only the specialization of the four-term law on consecutive arguments is needed. -/
theorem consecutive (J : ℤ → ℤ → Bit)
    (symm : ∀ x y : ℤ, x % 3 ≠ 0 → y % 3 ≠ 0 → J x y = J y x)
    (four : ∀ t : ℤ, t % 3 = 1 →
      J (t+1) t + J t (t+1) + J 1 t + J 1 (t+1) = 0)
    (t : ℤ) (ht : t % 3 = 1) : J (t+1) 1 = J t 1 := by
  have h := four t ht
  rw [symm (t+1) t (by omega) (by omega),
      symm 1 t (by decide) (by omega), symm 1 (t+1) (by decide) (by omega)] at h
  exact (show ∀ x y z : Bit, x+x+y+z = 0 → z = y by decide) _ _ _ h

variable {α : Type} (H : ℤ → α) (L : ℤ)

theorem translate (odd : L % 2 = 1) (three : L % 3 = 0)
    (per : ∀ t, H (t+L) = H t)
    (dbl : ∀ t : ℤ, t % 3 ≠ 0 → H (2*t) = H t)
    (adj : ∀ t : ℤ, t % 3 = 1 → H (t+1) = H t)
    (t : ℤ) (ht : t % 3 = 1) : H (t+3) = H t := by
  have step (u : ℤ) (hu : u % 3 = 1) (ho : u % 2 = 1) : H (u+3) = H u := by
    let x := (u+1)/2
    have hx : x % 3 = 1 := by dsimp [x]; omega
    have eq : u = 2*x-1 := by dsimp [x]; omega
    calc
      H (u+3) = H (2*(x+1)) := by congr 1; omega
      _ = H (x+1) := dbl _ (by omega)
      _ = H x := adj x hx
      _ = H (2*x) := (dbl x (by omega)).symm
      _ = H (u+1) := by congr 1; omega
      _ = H u := adj _ hu
  by_cases h : t % 2 = 1
  · exact step t ht h
  · rw [← per (t+3), ← per t, show t+3+L = t+L+3 by omega]
    exact step _ (by omega) (by omega)


theorem vanishes (J : ℤ → ℤ → Bit)
    (odd : L % 2 = 1) (three : L % 3 = 0)
    (per : ∀ t, J (t+L) 1 = J t 1)
    (neg : ∀ t, J (-t) 1 = J t 1)
    (dbl : ∀ t : ℤ, t % 3 ≠ 0 → J (2*t) 1 = J t 1)
    (symm : ∀ x y : ℤ, x % 3 ≠ 0 → y % 3 ≠ 0 → J x y = J y x)
    (four : ∀ t : ℤ, t % 3 = 1 →
      J (t+1) t + J t (t+1) + J 1 t + J 1 (t+1) = 0)
    (base : J 1 1 = 0)
    (t : ℤ) (ht : t % 3 ≠ 0) : J t 1 = 0 := by
  have shift : ∀ u : ℤ, u % 3 = 1 → J (u+3) 1 = J u 1 :=
    translate (fun x => J x 1) L odd three per dbl (consecutive J symm four)
  have walk (i : ℤ) : J (3*i+1) 1 = 0 := by
    induction i using Int.induction_on with
    | zero => simpa using base
    | succ n ih =>
      rw [show 3*((n:ℤ)+1)+1 = 3*n+1+3 by omega, shift (3*n+1) (by omega)]
      exact ih
    | pred n ih =>
      rw [← shift (3*(-(n:ℤ)-1)+1) (by omega),
          show 3*(-(n:ℤ)-1)+1+3 = 3*(-(n:ℤ))+1 by omega]
      exact ih
  by_cases h : t % 3 = 1
  · exact (show J t 1 = J (3*(t/3)+1) 1 by congr 1; omega).trans (walk _)
  · rw [← neg t]
    exact (show J (-t) 1 = J (3*((-t)/3)+1) 1 by congr 1; omega).trans (walk _)

end FirstPrimes.Adjacent
