import ProjectedDigits

/-!
A fixed global half and its propagation through arbitrary local depth.
Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted.
-/
namespace FirstPrimes.OddOrbit
open Function
variable {G V W D M : Type*} [AddCommGroup G] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup D] [AddCommGroup M] {r : ℕ}

/-- Two equal cycles of odd length or, with padded labels, one odd cycle
and one fixed branch. The latter can be padded by r copies of its one
label, which preserves the sum since r is odd. -/
structure KummerInput (τ : G →+ G) (s : V →+ V) (r : ℕ)
    (a : G → Bool → ℕ → V) : Prop where
  odd : Odd r
  period : ∀ x, τ^[r] x=x
  periodScalar : ∀ x, s^[r] x=x
  exponent : ∀ v : V, v+v=0
  labels : ∀ x, τ x=x → Labels s r (a x)
  kernel : ∀ x, τ x=x → (∀ b i, a x b i = a x false 0) → ∃ y, y+y=x

theorem fixed_half_of_digits {τ : G →+ G} {s : V →+ V} {a : G → Bool → ℕ → V}
    (h : KummerInput τ s r a) {L : V →+ W} (recognize : DigitCriterion s r L)
    {x : G} (fixed : τ x=x)
    (zero : ∀ b i, L (a x b i - a x false 0) = 0) :
    ∃ z, τ z=z ∧ z+z=x := by
  apply invariant_half h.odd τ h.period x fixed
  apply h.kernel x fixed
  intro b i
  exact sub_eq_zero.mp (recognize _
    (labels_moving h.odd s h.periodScalar h.exponent (h.labels x fixed) b false i 0)
    (zero b i))

/-- D is the product of local groups, C the quotient obstruction map.
A nonzero local two-torsion discrepancy has a nonzero obstruction. -/
theorem synchronize (C : D →+ M)
    (detected : ∀ t : D, t+t=0 → C t=0 → t=0)
    {y z : D} (eq : y+y=z+z) (agree : C y=C z) : y=z := by
  apply sub_eq_zero.mp
  exact detected (y-z) (by rw [sub_add_sub_comm,eq,sub_self])
    (by rw [map_sub,agree,sub_self])

/-- At depth one an obstruction outside the two-torsion span excludes
every other half of the same local element. -/
theorem exclude_half (C : D →+ M)
    {y z : D} (eq : y+y=z+z) (outside : ∀ t : D, t+t=0 → C y ≠ C t) :
    C z ≠ 0 := by
  intro hz
  exact outside (y-z) (by rw [sub_add_sub_comm,eq,sub_self])
    (by rw [map_sub,hz,sub_zero])

/-- localize is the diagonal map, R n is the prescribed tangent at depth
n+1. The shallow obstruction allows either failure of local divisibility
or an exhibited local half whose image is outside the two-torsion span. -/
theorem orbit_descent {τ : G →+ G} {s : V →+ V} {a : G → Bool → ℕ → V}
    (h : KummerInput τ s r a) {L : V →+ W} (recognize : DigitCriterion s r L)
    (localize : G →+ D) (C : D →+ M) (R : ℕ → D → Prop)
    (digits : ∀ x n, τ x=x → R n (localize x) → ∀ b i, L (a x b i - a x false 0)=0)
    (global : ∀ y, τ y=y → C (localize y)=0)
    (detected : ∀ t : D, t+t=0 → C t=0 → t=0)
    (deep : ∀ n d, R (n+1) d → ∃ t, t+t=d ∧ R n t ∧ C t=0)
    (shallow : ∀ d, R 0 d → (¬ ∃ y, y+y=d) ∨
      ∃ y, y+y=d ∧ ∀ t : D, t+t=0 → C y ≠ C t)
    (n : ℕ) (x : G) (fixed : τ x=x) : ¬ R n (localize x) := by
  induction n generalizing x with
  | zero =>
    intro hx
    obtain ⟨y,fy,hy⟩ := fixed_half_of_digits h recognize fixed (digits x 0 fixed hx)
    have eq : localize y + localize y = localize x := by rw [← map_add,hy]
    rcases shallow _ hx with hn | ⟨z,hz,hout⟩
    · exact hn ⟨_,eq⟩
    · exact exclude_half C (hz.trans eq.symm) hout (global y fy)
  | succ n ih =>
    intro hx
    obtain ⟨y,fy,hy⟩ := fixed_half_of_digits h recognize fixed (digits x (n+1) fixed hx)
    obtain ⟨z,hz,hzR,hzC⟩ := deep n _ hx
    have eq : localize y + localize y = z+z := by rw [← map_add,hy,hz]
    apply ih y fy
    rw [synchronize C detected eq ((global y fy).trans hzC.symm)]
    exact hzR

end FirstPrimes.OddOrbit
