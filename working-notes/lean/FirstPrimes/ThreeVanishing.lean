import FirstPrimes.AuxiliaryThree

/-! Final deductions of §5. Extend a bit by zero off primitive pairs.
The four pairs of the four-term identity have the same three-way gcd.
Doubling one coordinate preserves primitivity at an odd level. -/
namespace FirstPrimes.ThreeVanishing
open FirstPrimes.Adjacent FirstPrimes.AuxiliaryThree

variable (H : ℤ → ℤ → Bit)

private theorem axes (axis : ∀ x, H x 0 = 0)
    (sym : ∀ x y, H x y = H y x) (step : ∀ x y, H x y = H x (x+y))
    (a b : ℕ) : H a b = 0 := by
  by_cases ha : a = 0
  · simp only [ha,Nat.cast_zero]; rw [sym,axis]
  by_cases hb : b = 0
  · simp only [hb,Nat.cast_zero]; rw [axis]
  by_cases hab : a ≤ b
  · have h := axes axis sym step a (b-a)
    rw [step, Nat.cast_sub hab, add_sub_cancel] at h
    exact h
  · have h := axes axis sym step b (a-b)
    rw [step, Nat.cast_sub (by omega : b ≤ a), add_sub_cancel] at h
    rw [sym]
    exact h
termination_by a+b
decreasing_by all_goals omega

/-- Once values touching 3 vanish, four terms and signs suffice. -/
theorem adjoined (neg₁ : ∀ a b, H (-a) b = H a b)
    (neg₂ : ∀ a b, H a (-b) = H a b)
    (four : ∀ x y, Four H x y)
    (left : ∀ a b : ℤ, a%3 = 0 → H a b = 0)
    (right : ∀ a b : ℤ, b%3 = 0 → H a b = 0)
    (x y : ℤ) : H x y = 0 := by
  have sym (a b : ℤ) : H a b = H b a := by
    by_cases ha : a%3 = 0
    · rw [left _ _ ha, right _ _ ha]
    by_cases hb : b%3 = 0
    · rw [right _ _ hb,left _ _ hb]
    exact symmetry H a b left neg₁ neg₂ ha hb (four _ _) (four _ _)
  have step (a b : ℤ) := shear H a b (four _ _) (sym _ _)
  have hh (a b : ℕ) := axes H (fun t => right t 0 rfl) sym step a b
  have h := hh x.natAbs y.natAbs
  rw [Int.natCast_natAbs,Int.natCast_natAbs] at h
  rcases le_total 0 x with h1|h1
  · rw [abs_of_nonneg h1] at h
    rcases le_total 0 y with h2|h2
    · rwa [abs_of_nonneg h2] at h
    · rwa [abs_of_nonpos h2,neg₂] at h
  · rw [abs_of_nonpos h1,neg₁] at h
    rcases le_total 0 y with h2|h2
    · rwa [abs_of_nonneg h2] at h
    · rwa [abs_of_nonpos h2,neg₂] at h

/-- Paired levels. Movement and scaling supply the representative t.
Symmetry on nonmultiples of three yields the necessary doubling rule. -/
theorem paired (L : ℤ) (odd : L%2 = 1) (three : L%3 = 0)
    (per : ∀ t, H (t+L) 1 = H t 1)
    (neg : ∀ t, H (-t) 1 = H t 1)
    (sym : ∀ a b : ℤ, a%3 ≠ 0 → b%3 ≠ 0 → H a b = H b a)
    (swap : ∀ a b, H a b = H (2*b) a)
    (four : ∀ a b, Four H a b) (base : H 1 1 = 0)
    (x y t : ℤ) (ht : t%3 ≠ 0) (move : H x y = H t 1) : H x y = 0 := by
  rw [move]
  apply vanishes L H odd three per neg _ sym _ base t ht
  · intro u hu
    exact (swap 1 u).symm.trans (sym 1 u (by decide) hu)
  · intro u _
    have h := four (u+1) u
    unfold Four at h
    rwa [show u+1-u = 1 by omega] at h

/-- The shear at a vertex divisible by three, in both orientations.
The second orientation needs the oddness of the period. -/
theorem interior (L : ℕ) (odd : L%2 = 1)
    (per : ∀ a b k : ℤ, H a (b+k*L) = H a b)
    (swap : ∀ a b, H a b = H (2*b) a)
    (four : ∀ a b, Four H a b)
    (off : ∀ a b : ℤ, a%3 ≠ 0 → b%3 ≠ 0 → H a b = 0)
    (c d : ℤ) (hc : c%3 = 0) (hd : d%3 ≠ 0) :
    H c d = H c (c+d) ∧ H d c = H (c+d) c := by
  have step (a b : ℤ) (ha : a%3 = 0) (hb : b%3 ≠ 0) : H a b = H a (a+b) := by
    exact shear H a b (four _ _) (by rw [off _ _ (by omega) hb,off _ _ hb (by omega)])
  refine ⟨step c d hc hd, ?_⟩
  have walk (n : ℕ) : H (2*c) d = H (2*c) (d+n*(2*c)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (d+(n:ℤ)*(2*c))%3 ≠ 0 := by
        rw [Int.add_emod,Int.mul_emod,show (2*c)%3 = 0 by omega,mul_zero,
          Int.zero_emod,add_zero,Int.emod_emod]
        exact hd
      rw [ih, step (2*c) _ (by omega) h]
      push_cast
      congr 1
      ring
  have e : (↑(L/2+1) : ℤ)*2 = L+1 := by omega
  rw [swap d c,swap (c+d) c,walk (L/2+1),← mul_assoc,e,
    show d+((L:ℤ)+1)*c = c+d+c*L by ring,per]

end FirstPrimes.ThreeVanishing
