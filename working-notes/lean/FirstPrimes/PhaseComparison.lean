import FirstPrimes.OddGauss
import FirstPrimes.TraceQuotient

/-! The signature comparison. All four phases and the cyclic
representatives are explicit hypotheses. We prove nonvanishing. -/
namespace FirstPrimes.PhaseComparison
open FirstPrimes.TraceUnits FirstPrimes.OddGauss Finset
variable {ι K : Type} [Field K] {ω : K}

theorem sign_add : ∀ a b : ZMod 2, sign (a+b)=sign a * sign b := by decide

def signature (s : Finset ι) (w : ι → ZMod 2) : ℤ := ∑ i ∈ s, sign (w i)

theorem one (w h f : ZMod 2) (hw : ω^4 = -1) :
    ω ^ (sign (w+f) - sign w - sign (w+h+f) + sign (w+h)) = (sign (h*f):K) := by
  have small : ∀ a b c : ZMod 2,
      (sign (a+c) - sign a - sign (a+b+c) + sign (a+b) = 0 ∧ sign (b*c)=1) ∨
      (sign (a+c) - sign a - sign (a+b+c) + sign (a+b) = 4 ∧ sign (b*c) = -1) ∨
      (sign (a+c) - sign a - sign (a+b+c) + sign (a+b) = -4 ∧ sign (b*c) = -1) := by decide
  rcases small w h f with ⟨e,t⟩|⟨e,t⟩|⟨e,t⟩ <;> rw [e,t] <;> simp [zpow_neg,zpow_ofNat,hw]

theorem infinity (s : Finset ι) (w h f : ι → ZMod 2) (hw : ω^4 = -1) (nw : ω≠0) :
    ω^(signature s (w+f)-signature s w-signature s (w+h+f)+signature s (w+h)) =
      (sign (∑ i ∈ s, h i*f i):K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signature,sign]
  | @insert i s hi ih =>
    simp only [signature,sum_insert hi,Pi.add_apply] at ih ⊢
    rw [show ∀ a b c d e f g h : ℤ,
      a+b-(c+d)-(e+f)+(g+h) = (a-c-e+g)+(b-d-f+h) by intros;ring,
      zpow_add₀ nw,one _ _ _ hw,ih,sign_add,Int.cast_mul]

variable {n d : ℕ} {a b c y : ℤ} {ψ φ : ℤ → K}

/-- Unnormalized version of the phase formula. The two multipliers L and
T are the determinant normalization and the sum at two respectively. -/
def Row (n : ℕ) (ψ : ℤ → K) (a c : ℤ) (L T U ω : K)
    (s : Finset ι) (w f : ι → ZMod 2) : Prop :=
  G n ψ a = L*T*ω^(signature s w) ∧
  G n ψ (a*c) = L*U*ω^(signature s (w+f))

theorem row [CharZero K] (o : Odd n) (add : Character n ψ) (pa : a.natAbs.Coprime n)
    (pc : c.natAbs.Coprime n) {L T U : K} {s : Finset ι} {w f : ι → ZMod 2}
    (r : Row n ψ a c L T U ω s w f) (nw : ω≠0) :
    (jacobiSym c n:K)*T = U*ω^(signature s (w+f)-signature s w) := by
  obtain ⟨h,j⟩ := r
  have nz := OddGauss.nonzero o add pa
  rw [h] at nz
  rw [ratio o add pa pc,h] at j
  have l := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).1).1
  rw [zpow_sub₀ nw,← mul_div_assoc,eq_div_iff (zpow_ne_zero _ nw)]
  apply mul_left_cancel₀ l
  linear_combination j

/-- The reference residue is a unit square modulo d. Denominator 1 is
included, and d and n need not be relatively prime. -/
theorem compare [CharZero K] (o : Odd n) (od : Odd d)
    (add : Character n ψ) (ad : Character d φ)
    (pa : a.natAbs.Coprime n) (pc : c.natAbs.Coprime n)
    (pb : b.natAbs.Coprime d) (py : y.natAbs.Coprime d)
    (sq : IsSquare (y:ZMod d))
    {L M T U : K} {s : Finset ι} {w h f : ι → ZMod 2}
    (first : Row n ψ a c L T U ω s w f) (second : Row d φ b y M T U ω s (w+h) f)
    (hw : ω^4 = -1) (nw : ω ≠ 0) :
    jacobiSym c n = sign (∑ i ∈ s, h i*f i) := by
  have unit : jacobiSym y d = 1 := by
    obtain ⟨u,hu⟩ := sq
    have r : y ≡ (u.val:ℤ)^2 [ZMOD (d:ℤ)] := by
      haveI : NeZero d := ⟨by have := Nat.odd_iff.mp od;omega⟩
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val,hu,pow_two]
    have e := jacobiSym.mod_left' r
    rw [jacobiSym.pow_left] at e
    have cop : y.gcd d = 1 := by
      change y.natAbs.gcd (d:ℤ).natAbs = 1
      rw [Int.natAbs_natCast];exact py.gcd_eq_one
    exact (jacobiSym.eq_one_or_neg_one cop).resolve_right (by nlinarith [sq_nonneg (jacobiSym (u.val:ℤ) d)])
  have z := OddGauss.nonzero o add pa
  rw [first.1] at z
  have nt := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp z).1).2
  have r := row o add pa pc first nw
  have t := row od ad pb py second nw
  rw [unit,Int.cast_one,one_mul] at t
  apply (Int.cast_injective (α:=K))
  apply mul_right_cancel₀ nt
  rw [r,← infinity s w h f hw nw,t]
  rw [show ∀ a b c d : ℤ, a-b-c+d = a-b-(c-d) by intros;ring,
    zpow_sub₀ nw (signature s (w+f)-signature s w) (signature s (w+h+f)-signature s (w+h))]
  rw [mul_left_comm,div_mul_cancel₀ _ (zpow_ne_zero _ nw)]

end FirstPrimes.PhaseComparison
