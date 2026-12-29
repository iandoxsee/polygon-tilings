import FourTests

/-! Reducing the unsigned residue data to the two tests, then sampling. -/
namespace FirstPrimes.FourNeighbors
open FirstPrimes.Lucas
variable {q : ℕ} [Fact q.Prime] {P Q A y : ℤ}

theorem signed_mod {u : ℤ} (ha : A = u*y^2) (h : A % 8 = 5) : u % 8 = 5 := by
  rw [ha,Int.mul_emod,sq,Int.mul_emod y y] at h
  have h₀ : 0 ≤ y % 8 := by omega
  have h₁ : y % 8 < 8 := by omega
  interval_cases y % 8 <;> norm_num at h <;> omega

theorem square_mod (h : Q % 4 = 2) : Q^2 % 8 = 4 := by
  rw [sq,Int.mul_emod]
  rcases (show Q%8 = 2 ∨ Q%8 = 6 by omega) with he|he <;> rw [he] <;> decide

/-- C is represented here by A. For either possible signed square
class the arithmetic tester hypotheses of §2 contradict §3. -/
theorem incompatible {D : ℤ}
    (h8 : A % 8 = 5) (hp : 0 < P) (hP : Tested A P)
    (hplus : (A = (q:ℤ)*y^2 ∧
      ∃ j : ℕ, (q:ℤ) ∣ U P (-Q) j ∧ Tested A (V P (-Q) j) ∧ Tested A (V P (-Q) (j+1))) ∨
      A = -(q:ℤ)*y^2 ∧ P^2-4*Q < 0 ∧ Q = 4*D ∧ Tested A D ∧
      ∃ k : ℕ, (q:ℤ) ∣ U P (-Q) (k+1) ∧ Tested A (V P (-Q) (k+1)) ∧
        Tested A (V P (-Q) k) ∧ Tested A (U P (-Q) k)) : False := by
  rcases hplus with ⟨ha,j,hu,h₁,h₂⟩|⟨ha,hd,he,hD,k,hu,h₁,h₂,h₃⟩
  · have hq := signed_mod ha h8
    exact tests_forward (by omega : q%8=5) ha hp hP hu h₁ h₂
  have hq := signed_mod ha h8
  exact tests_backward (by omega : q%8=3) ha hp hd he hP hD hu h₁ h₂ h₃

theorem stride_two {m : ℕ} (hm : 0 < m) (hcop : IsCoprime P (-Q)) (hQ : Q%4 = 2)
    (base : ∀ p t : ℤ, IsCoprime p (-t) → t%8 = 4 →
      ∃ l : ℕ, OddAt p (-t) l (2*m)) :
    ∃ l : ℕ, OddAt P (-Q) l (4*m) := by
  have hcop' := sampled_coprime hcop (by decide : 0 < 2)
  rw [neg_neg] at hcop'
  obtain ⟨l,hl⟩ := base _ _ hcop' (square_mod hQ)
  have hs : Supported 2 (2*m) := fun _ _ h => dvd_mul_of_dvd_left h _
  rw [show 4*m = 2*(2*m) by omega]
  refine ⟨l,odd_transfer (by decide : 0 < 2) (by omega : 0 < 2*m) hs ?_⟩
  rwa [neg_neg]

end FirstPrimes.FourNeighbors
