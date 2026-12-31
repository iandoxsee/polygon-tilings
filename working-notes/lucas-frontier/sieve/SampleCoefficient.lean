import SplitReturn

/-! The coefficient symbol in the sampled Jacobi argument.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitReturn
open FirstPrimes.Lucas FirstPrimes.CycloOrder NumberTheorySymbols

theorem coefficient (B D : ℤ) (pos : 0 < B) (cop : IsCoprime B D)
    (four : 4 ∣ D) (disc : 0 < B^2+4*D) :
    ∃ χ : ℤ, χ^2 = 1 ∧ ∀ j : ℕ, 0 < j →
      J(D | (U B D (j+1)).natAbs) = χ^j := by
  obtain ⟨c,rfl⟩ := four
  have co : (4*c).gcd (B.natAbs:ℤ) = 1 := by
    rw [Int.natAbs_of_nonneg pos.le]
    exact Int.isCoprime_iff_gcd_eq_one.mp cop.symm
  have odd : Odd B := by
    obtain ⟨x,y,h⟩ := cop
    by_contra ho
    obtain ⟨z,hz⟩ := not_not.mp (mt Int.not_even_iff_odd.mp ho)
    rw [hz] at h
    have hh : 2*(x*z + 2*y*c) = 1 := by linear_combination h
    omega
  have eq (j : ℕ) : U B (4*c) (j+1) ≡ B^j [ZMOD 4*c] := by
    induction j with
    | zero => simp [U]
    | succ j ih =>
      rw [U.eq_3, pow_succ']
      refine Int.ModEq.trans ?_ (ih.mul_left _)
      rw [Int.modEq_iff_dvd]
      simp
  refine ⟨J(4*c | B.natAbs),jacobiSym.sq_one co,?_⟩
  intro j _
  have pu := positive pos disc (Nat.succ_pos j)
  have e : (U B (4*c) (j+1)).natAbs ≡ B.natAbs^j [MOD 4*c.natAbs] := by
    rw [Nat.modEq_iff_dvd, show 4*c.natAbs = (4*c).natAbs by rw [Int.natAbs_mul]; rfl,
      ← Int.natAbs_pow, Int.natAbs_of_nonneg (pow_nonneg pos.le j),
      Int.natAbs_of_nonneg pu.le, Int.natCast_natAbs, abs_dvd]
    exact Int.modEq_iff_dvd.mp (eq j)
  have ob : Odd (B.natAbs^j) := by
    apply Odd.pow
    rw [Nat.odd_iff]
    rw [Int.odd_iff] at odd
    omega
  have ou : Odd (U B (4*c) (j+1)).natAbs := by
    have h := e.of_dvd (show 2 ∣ 4*c.natAbs from dvd_mul_of_dvd_left (by decide) _)
    exact Nat.odd_iff.mpr (Eq.trans h (Nat.odd_iff.mp ob))
  have f : (4*c) % 4 = 0 := by simp
  rw [← jacobiSym.pow_right, ← jacobiSym.div_four_left f (Nat.odd_iff.mp ou),
    ← jacobiSym.div_four_left f (Nat.odd_iff.mp ob), Int.mul_ediv_cancel_left _ (by decide),
    jacobiSym.mod_right c ou, jacobiSym.mod_right c ob, show _ % (4*c.natAbs) = _ from e]

end FirstPrimes.SplitReturn
#print axioms FirstPrimes.SplitReturn.coefficient
