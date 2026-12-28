import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Ring
namespace FirstPrimes.SignedQR

def twist (b d : ℤ) : ℤ := if b % 4 = 3 ∧ d % 4 = 1 then -1 else 1
def jump (b d : ℤ) : ℤ := if b < 0 ∧ 0 < d then -1 else 1

theorem signed (b d : ℤ) (hb : Odd b) (hd : Odd d) :
    jacobiSym b d.natAbs = twist b d * jump b d * jacobiSym (-d) b.natAbs := by
  have eb := Int.odd_iff.mp hb
  have ed := Int.odd_iff.mp hd
  have ob : Odd b.natAbs := Nat.odd_iff.mpr (by omega)
  have od : Odd d.natAbs := Nat.odd_iff.mpr (by omega)
  have qr := jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ob) (Nat.odd_iff.mp od)
  have nb : ZMod.χ₄ (b.natAbs : ZMod 4) = if b.natAbs % 4 = 3 then -1 else 1 := by
    split
    · apply ZMod.χ₄_nat_three_mod_four;assumption
    · apply ZMod.χ₄_nat_one_mod_four;omega
  have nd : ZMod.χ₄ (d.natAbs : ZMod 4) = if d.natAbs % 4 = 3 then -1 else 1 := by
    split
    · apply ZMod.χ₄_nat_three_mod_four;assumption
    · apply ZMod.χ₄_nat_one_mod_four;omega
  unfold twist jump
  rcases lt_or_ge b 0 with lb|lb <;> rcases lt_or_ge d 0 with ld|ld
  · rw [show b = -(b.natAbs:ℤ) by omega,show -d = (d.natAbs:ℤ) by omega,
      Int.natAbs_neg,Int.natAbs_natCast,jacobiSym.neg _ od,nd,← qr]
    split_ifs <;> omega
  · rw [show b = -(b.natAbs:ℤ) by omega,show d = (d.natAbs:ℤ) by omega,
      Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_natCast,
      jacobiSym.neg _ od,jacobiSym.neg _ ob,nd,nb,← qr]
    split_ifs <;> omega
  · rw [show b = (b.natAbs:ℤ) by omega,show -d = (d.natAbs:ℤ) by omega,
      Int.natAbs_natCast,← qr]
    split_ifs <;> omega
  · rw [show b = (b.natAbs:ℤ) by omega,show d = (d.natAbs:ℤ) by omega,
      Int.natAbs_natCast,Int.natAbs_natCast,jacobiSym.neg _ ob,nb,← qr]
    split_ifs <;> omega

end FirstPrimes.SignedQR
