import PeriodicFold
import Mathlib.Data.Finset.Card

namespace FirstPrimes.RoughLift
open scoped Classical

/-- A signed representative in the open interval, so that the two
orientations are interchangeable without a convention at zero. -/
def Hit (M d r a b y : ℕ) : Prop :=
  ∃ z : ℤ, (2*(b:ℤ)) ∣ z*M + (a:ℤ)*y - b ∧ |z| * d < (b:ℤ)*r

/-- The strict mixed count modulo two on the odd units up to Y. -/
noncomputable def strictCount (M d r Y a b : ℕ) : ℕ :=
  ((Finset.range (Y+1)).filter (fun y => y%2=1 ∧ y.Coprime M ∧ Hit M d r a b y)).card % 2

theorem hitPeriodic {M d r a b a' y : ℕ} (e : a' ≡ a [MOD 2*b]) :
    Hit M d r a' b y ↔ Hit M d r a b y := by
  obtain ⟨j,hj⟩ := e.dvd
  rw [Nat.cast_mul,Nat.cast_ofNat] at hj
  constructor
  · rintro ⟨z,⟨i,hi⟩,lt⟩
    refine ⟨z,⟨i+j*y,?_⟩,lt⟩
    linarith only [hi, congrArg (· * (y:ℤ)) hj]
  · rintro ⟨z,⟨i,hi⟩,lt⟩
    refine ⟨z,⟨i-j*y,?_⟩,lt⟩
    linarith only [hi, congrArg (· * (y:ℤ)) hj]

theorem hitReflect {M d r a b c k y : ℕ} (e : 2*k*b=a+c) :
    Hit M d r a b y ↔ Hit M d r c b y := by
  have ee : 2*(k:ℤ)*b=a+(c:ℤ) := by exact_mod_cast e
  constructor <;> rintro ⟨z,⟨i,hi⟩,lt⟩ <;>
    refine ⟨-z,⟨(k:ℤ)*y-i-1,?_⟩,by rwa [abs_neg]⟩ <;>
    linarith only [hi,congrArg (· * (y:ℤ)) ee]

theorem strictFoldRule (M d r Y : ℕ) : FoldRule (strictCount M d r Y) := by
  have per (a b a' : ℕ) (e : a' ≡ a [MOD 2*b]) :
      strictCount M d r Y a' b = strictCount M d r Y a b := by
    unfold strictCount
    simp only [hitPeriodic e]
  refine ⟨?_,per⟩
  intro a b c k h
  rcases h with h|h
  · apply per
    rw [h,show 2*k*b+c=c+2*b*k by ring]
    simp [Nat.ModEq]
  · unfold strictCount
    simp only [hitReflect h]

#print axioms strictFoldRule
end FirstPrimes.RoughLift
