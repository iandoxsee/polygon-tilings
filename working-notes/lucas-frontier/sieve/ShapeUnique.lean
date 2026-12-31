import GeneralData

/-! The dyadic indicator comes from parity, and each prime exponent
of the squarefree part is the corresponding exponent modulo two.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.ShapeUnique
open SplitFamilies

theorem squarefree_part {D D' v v' : ℕ} (sf : Squarefree D) (sf' : Squarefree D')
    (hv : v ≠ 0) (hv' : v' ≠ 0) (eq : D*v^2 = D'*v'^2) : D = D' := by
  apply Nat.eq_of_factorization_eq sf.ne_zero sf'.ne_zero
  intro p
  have e := congrArg (fun m : ℕ => m.factorization p) eq
  simp only [Nat.factorization_mul sf.ne_zero (pow_ne_zero 2 hv),
    Nat.factorization_mul sf'.ne_zero (pow_ne_zero 2 hv'),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at e
  have := sf.natFactorization_le_one p
  have := sf'.natFactorization_le_one p
  omega

theorem unique {D D' : ℕ} {b b' : Bool} {u u' : ℤ}
    (od : Odd D) (sf : Squarefree D) (ou : Odd u)
    (od' : Odd D') (sf' : Squarefree D') (ou' : Odd u')
    (eq : parameter D b u = parameter D' b' u') : D = D' ∧ b = b' := by
  have oua : Odd u.natAbs := Nat.odd_iff.mpr (by have := Int.odd_iff.mp ou; omega)
  have oua' : Odd u'.natAbs := Nat.odd_iff.mpr (by have := Int.odd_iff.mp ou'; omega)
  have h := Nat.odd_iff.mp (od.mul (oua.pow (n:=2)))
  have h' := Nat.odd_iff.mp (od'.mul (oua'.pow (n:=2)))
  have e := congrArg Int.natAbs eq
  apply And.intro
  · apply squarefree_part sf sf' oua.pos.ne' oua'.pos.ne'
    cases b <;> cases b' <;>
      norm_num [parameter,Int.natAbs_mul,Int.natAbs_pow,mul_assoc] at e <;> omega
  · cases b <;> cases b' <;>
      norm_num [parameter,Int.natAbs_mul,Int.natAbs_pow,mul_assoc] at e ⊢ <;> omega

#print axioms unique
end FirstPrimes.ShapeUnique
