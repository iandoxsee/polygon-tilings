import CorrectionNonzero
import GridEndpoint

/-! Removing the nonzero-target hypothesis from grid exclusion.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
variable {K : Type*} [Field K] [CharP K 2] {N M q p r Q : ℕ}
    {u : ℕ → ℕ → ℕ}

theorem validInverseExists (N : ℕ) : ∃ u, ValidInverse N u := by
  have h (a m : ℕ) : ∃ v : ℕ, 1<m → m.Coprime a → v<m ∧ a*v ≡ 1 [MOD m] := by
    by_cases hc : 1<m ∧ m.Coprime a
    · obtain ⟨t,ha,ht⟩ := Nat.chineseRemainder hc.2.symm 0 1
      obtain ⟨j,rfl⟩ := Nat.modEq_zero_iff_dvd.mp ha
      exact ⟨j%m,fun _ _ => ⟨Nat.mod_lt _ (by have := hc.1; omega),
        ((Nat.mod_modEq j m).mul_left a).trans ht⟩⟩
    exact ⟨0,fun hm co => (hc ⟨hm,co⟩).elim⟩
  exact ⟨fun a m => Classical.choose (h a m),fun a m _ => Classical.choose_spec (h a m)⟩

theorem nonzeroTarget (K : Type*) [Field K] [CharP K 2] (ho : Odd N) (prime : q.Prime)
    (large : 5≤q) (dq : q ∣ N) (dv : M ∣ N/q) :
    ¬ Meets N M (target K N) 0 := by
  obtain ⟨u,hu⟩ := validInverseExists N
  rw [show target K N = D K N u from funext (positiveInverse K hu)]
  exact nonzeroD hu ho prime large dq dv

theorem noExtreme (K : Type*) [Field K] [CharP K 2] (ho : Odd N) (prime : q.Prime)
    (large : 5≤q) (dq : q ∣ N) (dv : M ∣ N/q)
    (hr : r.Prime) (ne : q≠r) (dr : r ∣ N) {k : ℕ} (hk : k=0 ∨ k=N/2) :
    ¬ Meets N M (F K N k) (target K N) := by
  intro hit
  apply nonzeroTarget K ho prime large dq dv
  intro a ha hb
  rw [← hit a ha hb]
  rcases hk with eq|eq
  · simp [eq,F,gridSum]
  rw [eq,fullZero K a ho prime hr ne dq dr,fullZero K (a+M) ho prime hr ne dq dr]
  rfl

theorem exclusionFromGrid (ho : Odd N) (hN : N=M*Q) (cop : M.Coprime Q)
    (prime : q.Prime) (large : 5≤q) (dq : q ∣ Q)
    (base : ∀ d, SameSupport N d → (∀ s, ¬ repeated d s) →
      ExtremeOnly K d (strip Q d))
    (grid : ∀ d, SameSupport N d → ∀ s, repeated d s →
      (∀ t, repeated d t → s=t) → GridExcludes K d (strip Q d) s 0)
    (hp : repeated N p) (hr : r.Prime) (ne : p ≠ r) (dr : r ∣ N)
    (topTests : (∀ t, repeated N t → p=t) → GridExcludes K N M p (target K N)) :
    ∀ k, 2*k<N → ¬Meets N M (F K N k) (target K N) := by
  obtain ⟨v,hv⟩ := validInverseExists N
  have eq : target K N = D K N v := funext (positiveInverse K hv)
  rw [eq] at topTests ⊢
  have d : q ∣ N := dq.trans (by rw [hN];exact dvd_mul_left _ _)
  have dm : M ∣ N/q := by rw [hN,Nat.mul_div_assoc _ dq]; exact dvd_mul_right _ _
  exact exclusionMixed K ho hN cop base grid v hp hr ne dr topTests (nonzeroD hv ho prime large d dm)

end FirstPrimes.Spacing
