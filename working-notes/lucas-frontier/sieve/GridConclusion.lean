import GridInduction

/-! Combining lower-level input with the top-level correction.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
variable {K : Type*} [Field K] [CharP K 2] {N M Q n p : ℕ}

/-- A single comparison for each grid point suffices. The shift may be any
multiple of the period, not necessarily the period itself. -/
theorem gridByComparisons {g : ℕ → K}
    (tests : ∀ t, 0<t → t<p → ∃ a L : ℕ, 0<a ∧ a+L<N ∧ M ∣ L ∧
      F K N (candidate N p t) a + g a ≠ F K N (candidate N p t) (a+L) + g (a+L)) :
    GridExcludes K N M p g := by
  intro t ht ht' hit
  obtain ⟨a,L,ha,hb,hd,ne⟩ := tests t ht ht'
  exact ne (hit.jump ha hb hd)

theorem stripTop (ho : Odd N) (hN : N=M*Q) :
    strip Q N = M := by
  have hq : 0<Q := by
    have := ho.pos
    by_contra! h
    rw [hN, Nat.eq_zero_of_le_zero h, mul_zero] at this
    omega
  have he : N.gcd Q = Q := Nat.gcd_eq_right (hN.symm ▸ dvd_mul_left Q M)
  unfold strip
  rw [he,hN,Nat.mul_div_cancel _ hq]

variable
    (ho : Odd N) (hN : N=M*Q) (cop : M.Coprime Q)
    (base : ∀ d, SameSupport N d → (∀ p, ¬ repeated d p) →
      ExtremeOnly K d (strip Q d))
    (grid : ∀ d, SameSupport N d → ∀ p, repeated d p →
      (∀ r, repeated d r → p=r) → GridExcludes K d (strip Q d) p 0)

include ho hN cop base grid in
theorem zeroTarget : ExtremeOnly K N M := by
  have hs : SameSupport N N := ⟨dvd_refl _,fun _ _ h => h⟩
  simpa only [stripTop ho hN] using allExponents ho hN cop base grid hs

include ho hN cop base grid in
theorem arithmeticExclusion (u : ℕ → ℕ → ℕ)
    (hp : repeated N p)
    (topTests : (∀ r, repeated N r → p=r) →
      GridExcludes K N M p (D K N u))
    (full : Meets N M (F K N (N/2)) 0)
    (nonzero : ¬Meets N M (D K N u) 0) :
    ∀ k, 2*k<N → ¬Meets N M (F K N k) (D K N u) := by
  have hs : SameSupport N N := ⟨dvd_refl _,fun _ _ h => h⟩
  have lower (r : ℕ) (hr : repeated N r) :
      ExtremeOnly K (N/r) (lowerPeriod N r Q) :=
    allExponents ho hN cop base grid (hs.lower hr)
  intro k hk hit
  have ex : k=0 ∨ k=N/2 := by
    by_cases one : ∀ r, repeated N r → p=r
    · by_contra! inter
      obtain ⟨t,ht,ht',eq⟩ := gridReduction ho hN cop hp.1 hp.2 (lower p hp)
        hk inter.1 inter.2 (Or.inr hit)
      rw [eq] at hit
      exact topTests one t ht ht' hit
    push Not at one
    obtain ⟨r,hr,ne⟩ := one
    exact twoPrimes ho hN cop hp.1 hr.1 ne hp.2 hr.2 (lower p hp) (lower r hr) hk (.inr hit)
  apply nonzero
  intro a ha hb
  rw [← hit a ha hb]
  rcases ex with h|h
  · simp [h,F,gridSum]
  · rw [h]
    exact full a ha hb

end FirstPrimes.Spacing
