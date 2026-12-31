import LatticeRows
import LatticeBridge

/-! From integral lattice comparisons to contradiction for the four
families. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.LatticeRows
open LatticeDigit LatticeDigit.Coordinates FiniteTwo SplitFamilies
variable {k R A K : Type} [CommRing k] [CommRing R] [CharP R 2]
    [CommRing A] [Field K] [CharP K 2]
    {e M N a D₀ l j : ℕ} {C : LatticeDigit.Coordinates k R} {T : R}
    {double delta pure : Bool} {t : K}

def Pairs (C : LatticeDigit.Coordinates k R) (U : C.Lift A)
    (T V : R) (M N a : ℕ) (double delta : Bool) (bar : R →+* R) (α : A) : Prop :=
  Differences C.S T M N a double delta (fun d =>
    ∃ W : R, IsUnit W ∧ Nonempty (C.Comparison U W (d+bar d) α) ∧
      Nonempty (C.Comparison U (W*V) (d+bar d) α))

attribute [local instance] period_ne
variable (G : Chart C K (conductor N D₀) (max 4 (2^a)) T)
include G
theorem no_pairs [NeZero N] [Finite R] (on : Odd N) (hd : D₀ = 1 ∨ D₀ = 3)
    (lo : firstIndex double ≤ 2^a*N)
    (root : ∃ t : K, IsPrimitiveRoot t (conductor N D₀))
    {V : R} (U : C.Lift A)
    (stable : ∀ t ∈ primitiveRoots (conductor N D₀) K, ∀ x y,
      G.coeff t x = 0 → G.coeff t (x*y) = 0)
    (test : TestUnit C.S T V (decide (N=1)))
    (bar : R →+* R) (inv : ∀ w, C.L (bar w) = C.L w)
    (comm : ∀ w, bar (C.D.d w) = C.D.d (bar w))
    (realV : bar V = V) (realI : bar (C.S^C.b) = C.S^C.b)
    (α : A) (one : U.π α + bar (U.π α) = 1) :
    ¬ Pairs C U T V (conductor N D₀) N a double delta bar α := by
  have facts : Odd (conductor N D₀) ∧ 1 < conductor N D₀ := by
    by_cases h : N = 1
    · rw [conductor,if_pos h]
      decide
    rw [conductor,if_neg h]
    have od : Odd D₀ := by rcases hd with rfl|rfl <;> decide
    have om := Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr
      (on.mul od)).of_dvd_left (Nat.lcm_dvd_mul _ _))
    exact ⟨om,lt_of_lt_of_le (by have := on.pos; omega : 1 < N)
      (Nat.le_of_dvd om.pos (Nat.dvd_lcm_left _ _))⟩
  have cp : (conductor N D₀).Coprime (max 4 (2^a)) := by
    rcases le_total 4 (2^a) with le|le
    · rw [max_eq_right le]
      exact (Nat.coprime_two_right.mpr facts.1).pow_right a
    · rw [max_eq_left le]
      exact (Nat.coprime_two_right.mpr facts.1).pow_right 2
  have hf := faithful G U stable
  obtain ⟨h₁,h₂⟩ := bins G hf facts.1 facts.2 cp (decide (N=1))
  have ht := period G hf
  obtain ⟨r,hr⟩ := facts.1
  rw [hr] at ht
  obtain ⟨hv,y,z,hy,hz,hg⟩ := test_log ⟨r,ht⟩ h₁ h₂ test
  let g := offset R (decide (N=1)) + y + z
  have fix : bar (C.S^C.b*g) = C.S^C.b*g := by
    have h := congrArg bar hg
    rw [comm, map_mul bar, realV, hg] at h
    rw [map_mul bar, realI, show bar g = g from (hv.mul_right_inj.mp h).symm]
  intro pairs
  apply contradiction G on hd lo root hy hz (delta:=delta)
  intro l j l' j' hl hj hl' hj'
  obtain ⟨W,hw,⟨P⟩,⟨Q⟩⟩ := pairs l j l' j' hl hj hl' hj'
  exact matrix_digit bar inv fix one hw hv hg P Q

end FirstPrimes.LatticeRows
#print axioms FirstPrimes.LatticeRows.no_pairs
