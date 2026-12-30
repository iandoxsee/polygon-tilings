import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
Two odd cycles and fixed halves. A label vector is specified on two copies of
the natural numbers with period r. Only label differences are required to be
equivariant. Thus there is no need to assume the branch at infinity is fixed.
Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted.
-/
namespace FirstPrimes.OddOrbit
open Finset Function
variable {G V L : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup L]
variable {r : ℕ}

def orbit (σ : G →+ G) (r : ℕ) : G →+ G where
  toFun x := ∑ i ∈ range r, (σ^[i]) x
  map_zero' := by
    have hz : ∀ i, σ^[i] 0 = 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', ih, map_zero]
    simp [hz]
  map_add' x y := by
    have hadd : ∀ i, σ^[i] (x+y) = σ^[i] x + σ^[i] y := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', ih, map_add, iterate_succ_apply', iterate_succ_apply']
    simp only [hadd, sum_add_distrib]

theorem orbit_def (σ : G →+ G) (x : G) :
    orbit σ r x = ∑ i ∈ range r, σ^[i] x := rfl

theorem orbit_fixed (σ : G →+ G) (x : G) (h : σ x = x) :
    orbit σ r x = r • x := by
  have hx : ∀ i, σ^[i] x = x := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', ih, h]
  simp [orbit_def, hx]

theorem orbit_left (σ : G →+ G) (per : ∀ x, σ^[r] x = x) (x : G) :
    σ (orbit σ r x) = orbit σ r x := by
  have h := sum_range_succ' (fun i => σ^[i] x) r
  rw [sum_range_succ, per x, iterate_zero_apply] at h
  rw [orbit_def, map_sum]
  simpa only [iterate_succ_apply'] using (add_right_cancel h).symm

theorem orbit_right (σ : G →+ G) (per : ∀ x, σ^[r] x = x) (x : G) :
    orbit σ r (σ x) = orbit σ r x := by
  have h := sum_range_succ' (fun i => σ^[i] x) r
  rw [sum_range_succ, per x, iterate_zero_apply] at h
  simpa only [orbit_def, iterate_succ_apply] using (add_right_cancel h).symm

theorem odd_scalar (hr : Odd r) (x : G) (two : x+x = 0) : r • x = x := by
  obtain ⟨k,rfl⟩ := hr
  rw [add_smul, one_smul, Nat.mul_comm, mul_smul, two_smul, two, smul_zero, zero_add]

/-- For two equal odd cycles, even parity implies vanishing orbit sum
of every pairwise difference of labels. Only the differences are canonical. -/
structure Labels (σ : V →+ V) (r : ℕ) (a : Bool → ℕ → V) : Prop where
  period : ∀ b, a b r = a b 0
  parity : (∑ i ∈ range r, a true i) + (∑ i ∈ range r, a false i) = 0
  equiv : ∀ b c i j, σ (a b i - a c j) = a b (i+1) - a c (j+1)

theorem labels_moving (hr : Odd r) (σ : V →+ V) (per : ∀ x, σ^[r] x = x)
    (two : ∀ x : V, x+x = 0) {a : Bool → ℕ → V} (ha : Labels σ r a)
    (b c : Bool) (i j : ℕ) : orbit σ r (a b i - a c j) = 0 := by
  let N := orbit σ r
  have constant (s : Bool) (n : ℕ) : N (a s n) = N (a s 0) := by
    have diff (m : ℕ) : N (a s (m+1) - a s m) = N (a s 1 - a s 0) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ha.equiv s s (m+1) m, show ∀ x, N (σ x) = N x from orbit_right σ per, ih]
    have hz : N (a s 1 - a s 0) = 0 := by
      have hh := congrArg N (sum_range_sub (a s) r)
      rw [ha.period, sub_self, map_zero, map_sum] at hh
      simpa only [diff, sum_const, card_range, odd_scalar hr _ (two _)] using hh
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := (diff n).trans hz
      rw [map_sub, sub_eq_zero] at h
      exact h.trans ih
  have h := congrArg N ha.parity
  simp only [map_add, map_sum, constant, sum_const, card_range, odd_scalar hr _ (two _)] at h
  rw [map_zero] at h
  have he : N (a true 0) = N (a false 0) := add_right_cancel (h.trans (two _).symm)
  change N _ = _
  rw [map_sub, constant b i, constant c j, sub_eq_zero]
  cases b <;> cases c <;> first | exact he | exact he.symm | rfl

theorem invariant_half (hr : Odd r) (τ : G →+ G) (per : ∀ x, τ^[r] x = x)
    (x : G) (fixed : τ x = x) (half : ∃ y, y+y=x) :
    ∃ z, τ z = z ∧ z+z=x := by
  obtain ⟨y,hy⟩ := half
  obtain ⟨k,hk⟩ := hr
  refine ⟨orbit τ r y - k • x, ?_, ?_⟩
  · rw [map_sub, orbit_left τ per, map_nsmul, fixed]
  · rw [sub_add_sub_comm, ← map_add, hy, orbit_fixed τ x fixed, hk, add_smul, mul_smul,
        one_smul, two_smul]
    abel

end FirstPrimes.OddOrbit

namespace FirstPrimes.OddOrbit
variable {G V : Type*} [AddCommGroup G] [AddCommGroup V]
variable {r : ℕ}

/-- A fixed two-torsion class determined by two odd orbits is zero.
The action on its binary label values is trivial. -/
theorem fixed_torsion_zero (hr : Odd r) (τ : G →+ G)
    (two : ∀ v : V, v+v=0)
    (labels : ∀ w : G, τ w = w → w+w=0 →
      ∃ a : Bool → ℕ → V, Labels (AddMonoidHom.id V) r a ∧
       ((∀ b c i j, a b i = a c j) → w=0))
    {w : G} (inv : τ w = w) (tor : w+w=0) : w=0 := by
  obtain ⟨a,ha,hw⟩ := labels w inv tor
  apply hw
  intro b c i j
  have h := labels_moving hr (AddMonoidHom.id V)
    (fun x => by change id^[r] x = x; simp) two ha b c i j
  rwa [orbit_fixed (AddMonoidHom.id V) _ (by rfl), odd_scalar hr _ (two _), sub_eq_zero] at h

theorem half_unique (τ : G →+ G)
    (no_torsion : ∀ w : G, τ w=w → w+w=0 → w=0)
    {y z : G} (fy : τ y = y) (fz : τ z = z) (eq : y+y=z+z) : y=z := by
  apply sub_eq_zero.mp
  exact no_torsion (y-z) (by rw [map_sub, fy, fz]) (by rw [sub_add_sub_comm, eq, sub_self])

end FirstPrimes.OddOrbit
