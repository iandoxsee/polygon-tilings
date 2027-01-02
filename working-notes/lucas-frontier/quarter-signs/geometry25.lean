import OrbitDescent

namespace Granville.Collision

/-- At a closed point, all except perhaps the cluster containing
the reduction have zero sum. Total zero gives the last cluster too. -/
theorem lastCluster {C V : Type} [Fintype C] [AddCommGroup V]
    (f : C → V) (total : ∑ c, f c = 0) (c : C)
    (away : ∀ i, i ≠ c → f i = 0) : f c = 0 := by
  classical
  rw [Finset.sum_eq_single c] at total
  · exact total
  · exact fun i _ hi => away i hi
  · simp

/-- Norms and multiplicities are additive maps on the binary values.
An arbitrary field extension can be used at each point. -/
theorem globalSum {T P V : Type} [Fintype T] [Fintype P] [AddCommGroup V]
    {A : P → Type} [∀ p, AddCommGroup (A p)]
    (f : ∀ p, T → A p) (norm : ∀ p, A p →+ V)
    (zero : ∀ p, ∑ t, f p t = 0) :
    ∑ t, ∑ p, norm p (f p t) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  rw [← map_sum, zero, map_zero]

/-- Inertia makes the entries in either odd fiber constant.
For two fibers this is applied to the pairwise sums. -/
theorem oddFiber {T V : Type} [Fintype T] [AddCommGroup V]
    (h : Odd (Fintype.card T)) (binary : ∀ x : V, x+x = 0)
    (f : T → V) (v : V) (same : ∀ i, f i = v)
    (zero : ∑ i, f i = 0) : v = 0 := by
  simp only [same, Finset.sum_const, Finset.card_univ] at zero
  obtain ⟨a, ha⟩ := h
  rw [ha, add_smul, one_smul, mul_comm, mul_smul, two_smul,
    binary, smul_zero, zero_add] at zero
  exact zero

/-- Handles both the common valuation shift on a single odd orbit
and the equality of two local square classes in a paired cluster. -/
theorem pairEqual {T V : Type} [Fintype T] [AddCommGroup V]
    (h : Odd (Fintype.card T)) (binary : ∀ x : V, x+x = 0)
    (a b : T → V) (x y : V) (ha : ∀ i, a i = x) (hb : ∀ i, b i = y)
    (zero : ∑ i, (a i + b i) = 0) : x = y := by
  have z := oddFiber h binary (fun i => a i + b i) (x + y)
    (fun i => by rw [ha, hb]) zero
  exact add_right_cancel (z.trans (binary y).symm)

#print axioms lastCluster
#print axioms globalSum
#print axioms oddFiber
#print axioms pairEqual
end Granville.Collision
