import Mathlib.Tactic.Ring

namespace FirstPrimes.WrongAnchors

-- The symmetric difference of two prefixes.
def band (a s y : ℤ) : Prop := (a < y ∧ y ≤ s) ∨ (s < y ∧ y ≤ a)

-- The two bands agree up to a constant on opposite pairs. Each displayed
-- representation of y gives a positive magnitude of k*x modulo t.
def comparison (k t a b s : ℤ) : Prop :=
  ∃ c : Prop, ∀ x y : ℤ, 1 ≤ x → 2*x < t → 1 ≤ y → 2*y < t →
    (k*x = y ∨ k*x = t-y ∨ k*x = t+y ∨ k*x = 2*t-y ∨ k*x = 2*t+y) →
    (band a s y ↔ (band b s x ↔ c))

-- A transition on the left forces one of the two cuts on the right.
theorem transfer {k t a b s : ℤ} (comp : comparison k t a b s)
    (x y z : ℤ) (lo : 1 ≤ x) (hi : 2*(x+1) < t)
    (ylo : 1 ≤ y) (yhi : 2*y < t) (zlo : 1 ≤ z) (zhi : 2*z < t)
    (prev : k*x = y ∨ k*x = t-y ∨ k*x = t+y)
    (next : k*(x+1) = z ∨ k*(x+1) = t-z ∨ k*(x+1) = t+z)
    (flip : ¬(band a s y ↔ band a s z)) : x = b ∨ x = s := by
  obtain ⟨c, h⟩ := comp
  have hp := h x y lo (by omega) ylo yhi (by tauto)
  have hn := h (x+1) z (by omega) hi zlo zhi (by tauto)
  by_contra bad
  apply flip
  rw [hp, hn]
  have e : band b s x ↔ band b s (x+1) := by unfold band; omega
  rw [e]

theorem five {t a b s : ℤ} (large : 101 ≤ t) (ref : s = t/3 ∨ s = t/6)
    (comp : comparison 5 t a b s) : s - 10 ≤ a ∧ a ≤ s + 10 := by
  by_contra far
  have h₁ := transfer comp (s/5) (5*(s/5)) (5*(s/5+1))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by unfold band; omega)
  have h₂ := transfer comp ((t+s)/5) (5*((t+s)/5)-t) (5*((t+s)/5+1)-t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by unfold band; omega)
  omega

theorem two {t a b s : ℤ} (large : 101 ≤ t) (ref : s = t/3 ∨ s = t/6)
    (comp : comparison 2 t a b s) (far : a < s - 10 ∨ s + 10 < a) :
    s = t/3 ∧ b = s/2 ∧ (a < 10 ∨ t/2-10 < a) := by
  have h₁ := transfer comp (s/2) (2*(s/2)) (2*(s/2+1))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by unfold band; omega)
  have h₂ := transfer comp ((t-s-1)/2) (t-2*((t-s-1)/2)) (t-2*((t-s-1)/2+1))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by unfold band; omega)
  refine ⟨by omega, by omega, ?_⟩
  by_contra interior
  have h₃ := transfer comp (a/2) (2*(a/2)) (2*(a/2+1))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by unfold band; omega)
  omega

#print axioms transfer
#print axioms five
#print axioms two


-- Test two points on opposite sides of s when the left band is short.
theorem near {k t a b s : ℤ} (large : 1001 ≤ t) (ref : s = t/3 ∨ s = t/6)
    (step : k = 2 ∨ k = 5) (comp : comparison k t a b s)
    (small : s - 10 ≤ a ∧ a ≤ s + 10) : s - 10 ≤ b ∧ b ≤ s + 10 := by
  obtain ⟨c, h⟩ := comp
  have off (x : ℤ) (hx : x = s - 10 ∨ x = s + 11) : ¬(band b s x ↔ c) := by
    rcases step with rfl | rfl
    · rcases ref with hs | hs
      · rw [← h x (t-2*x) (by omega) (by omega) (by omega) (by omega) (by omega)]
        unfold band; omega
      · rw [← h x (2*x) (by omega) (by omega) (by omega) (by omega) (by omega)]
        unfold band; omega
    · rcases ref with hs | hs
      · rw [← h x (2*t-5*x) (by omega) (by omega) (by omega) (by omega) (by omega)]
        unfold band; omega
      · rw [← h x (t-5*x) (by omega) (by omega) (by omega) (by omega) (by omega)]
        unfold band; omega
  have l := off (s - 10) (.inl rfl)
  have r := off (s + 11) (.inr rfl)
  have link (p q v : Prop) (x : ¬(p ↔ v)) (y : ¬(q ↔ v)) : p ↔ q := by clear h off l r ref step small; tauto
  have e := link _ _ _ l r
  unfold band at e
  omega

theorem alternatives {k t a b s : ℤ} (large : 1001 ≤ t) (ref : s = t/3 ∨ s = t/6)
    (step : k = 2 ∨ k = 5) (comp : comparison k t a b s) :
    ((s - 10 ≤ a ∧ a ≤ s + 10) ∧ (s - 10 ≤ b ∧ b ≤ s + 10)) ∨
    (k = 2 ∧ s = t/3 ∧ b = t/6 ∧ (a < 10 ∨ t/2-10 < a)) := by
  by_cases small : s - 10 ≤ a ∧ a ≤ s + 10
  · exact .inl ⟨small, near large ref step comp small⟩
  rcases step with rfl | rfl
  · obtain ⟨hs, hb, ha⟩ := two (by omega) ref comp (by omega)
    exact .inr ⟨rfl, hs, by omega, ha⟩
  · exact False.elim (small (five (by omega) ref comp))

#print axioms near
#print axioms alternatives

end FirstPrimes.WrongAnchors
