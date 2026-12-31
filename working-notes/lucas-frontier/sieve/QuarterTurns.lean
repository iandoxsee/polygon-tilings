import Mathlib.Data.Nat.ModEq
/-! Real-sign descent in common-quarter.md. The underlying research made
extensive use of Astra 6.3. -/
namespace FirstPrimes.QuarterTurns

def cosNeg (k : ℕ) : Bool := decide (k%4 = 1 ∨ k%4 = 2)
def sinNeg (k : ℕ) : Bool := decide (2 ≤ k%4)
def chi (j : ℕ) : Bool := decide (j%4 = 3)
def wave (k j : ℕ) : Bool := sinNeg k ^^ chi j

/-- k, j and h are the quadrant and the label and multiplier modulo 4.
Doubling the angle gives quadrant 2k+e with e either zero or one. -/
theorem turns : ∀ (k j h : Fin 4) (e : Fin 2),
    j.val%2 = 1 → h.val%2 = 1 →
    (cosNeg k.val ^^ cosNeg (k.val+j.val)) = !(wave (2*k.val+e.val) j.val) ∧
    (wave k.val j.val ^^ wave (k.val+j.val) (h.val*j.val)) =
    (wave (2*k.val+e.val) j.val ^^ chi h.val) := by decide

theorem bottom (m i : ℕ) (hm : m%2 = 1) (hi : 2*i < m) :
    wave 0 (m-2*i) = (chi m ^^ decide (i%2 = 1)) := by
  rcases (show m%4=1 ∨ m%4=3 by omega) with a|a <;>
    rcases (show i%2=0 ∨ i%2=1 by omega) with b|b <;>
    simp [wave,sinNeg,chi,a,b] <;> omega

#print axioms turns
#print axioms bottom
end FirstPrimes.QuarterTurns

namespace FirstPrimes.QuarterTurns
variable {ι : Type*}

/-- P is orthogonality to every test. Fix an initial word at level b+1.
If its first difference is orthogonal, then the bottom word is too.
Only that first difference requires an arithmetic input. -/
theorem descend (P : (ι → Bool) → Prop)
    (add : ∀ f g, P f → P g → P (fun j => f j ^^ g j))
    (const : ∀ c, P (fun _ => c))
    (W : ℕ → ι → Bool) (h : ℕ → ι → ι) (b : ℕ)
    (translate : ∀ i < b, ∀ f, P f → P (fun j => f (h i j)))
    (step : ∀ i < b, ∃ c, ∀ j, (W (i+1) j ^^ W (i+1) (h i j)) = (W i j ^^ c))
    (C : ι → Bool) (first : ∃ c, ∀ j, (C j ^^ C (h b j)) = (W b j ^^ c))
    (arith : P (fun j => C j ^^ C (h b j))) : P (W 0) := by
  have strip : ∀ f g : ι → Bool, P f → (∃ c, ∀ j, f j = (g j ^^ c)) → P g := by
    intro f g hf hc
    obtain ⟨c, hc⟩ := hc
    have e : (fun j => f j ^^ c) = g := by
      funext j
      rw [hc]
      cases g j <;> cases c <;> rfl
    rw [← e]
    exact add f _ hf (const c)
  have down : ∀ i ≤ b, P (W i) → P (W 0) := by
    intro i
    induction i with
    | zero => exact fun _ h0 => h0
    | succ i ih =>
      intro hi hp
      apply ih (by omega)
      exact strip _ _ (add _ _ hp (translate i hi _ hp)) (step i hi)
  exact down b le_rfl (strip _ _ arith first)

#print axioms descend
end FirstPrimes.QuarterTurns
