import LayerPrimitive

/-! The elementary order, multiplicity and radical bookkeeping for the
varying-field argument. No ABC or height inequality is assumed by these
order lemmas. The last lemma takes integer-scaled bounds as hypotheses. -/

open LayerPrimitive
namespace CyclotomicOrderSieve

/-- d is the order of the reduced root ratio and m that of its kth power.
    A proper order can only lose a prime not in m, even when gcd(k,m)>1. -/
theorem oldOrder {m k d : Nat} (hm : 0 < m) (hk : 0 < k)
    (order : ∀ i, d ∣ k*i ↔ m ∣ i) (old : d ≠ k*m) :
    ∃ p, Prime p ∧ p ∣ k ∧ ¬ p ∣ m ∧ d ∣ (k/p)*m := by
  have h : d ∣ k*m := (order m).mpr (Nat.dvd_refl m)
  obtain ⟨s, hs⟩ := h
  have pos := Nat.mul_pos hk hm
  have big : 1 < s := by
    by_cases z : s = 0
    · simp [z] at hs
      omega
    by_cases o : s = 1
    · simp [o] at hs
      omega
    omega
  obtain ⟨p,hp,u,hu⟩ := prime_factor big
  have eq : k*m = d*u*p := by rw [hs, hu]; ac_rfl
  have dv : p ∣ k*m := eq.symm ▸ Nat.dvd_mul_left p (d*u)
  have no : ¬ p ∣ m := by
    intro pm
    have e : k*(m/p) = d*u := Nat.mul_right_cancel (by have := hp.1; omega : 0 < p)
      (by rw [Nat.mul_assoc, Nat.div_mul_cancel pm, eq])
    have lt := Nat.div_lt_self hm hp.1
    have dd : d ∣ k*(m/p) := by rw [e]; exact Nat.dvd_mul_right _ _
    have mm : 0 < m/p := by
      have := Nat.div_mul_cancel pm
      by_cases z : m/p = 0
      · simp [z] at this; omega
      exact Nat.pos_of_ne_zero z
    have := Nat.le_of_dvd mm ((order (m/p)).mp dd)
    omega
  have pk := (hp.split dv).resolve_right no
  refine ⟨p,hp,pk,no,?_⟩
  have e : (k/p)*m = d*u := by
    apply Nat.mul_right_cancel (by have := hp.1; omega : 0 < p)
    rw [← eq, Nat.mul_right_comm, Nat.div_mul_cancel pk]
  rw [e]
  exact Nat.dvd_mul_right _ _

/-- The simple terms cover twice the radical minus total multiplicity. -/
theorem simpleMass (xs : List (Nat × Nat)) (positive : ∀ x ∈ xs, 0 < x.1) :
    2 * (xs.map Prod.snd).sum ≤
    (xs.map (fun x => x.1*x.2)).sum +
    (xs.map (fun x => if x.1 = 1 then x.2 else 0)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have pos := positive x (by simp)
    have tail := ih (by intro y hy; exact positive y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    by_cases one : x.1 = 1
    · rw [if_pos one, one, Nat.one_mul]; omega
    have ge := Nat.mul_le_mul_right x.2 (show 2 ≤ x.1 by omega)
    rw [if_neg one]; omega

/-- A scaled form of the final budget. -/
theorem budget {H R S bad lost old cost arch : Nat}
    (abc : H ≤ R + bad + cost)
    (mass : 2*R ≤ H + arch + S + lost)
    (remove : lost ≤ old) :
    H ≤ S + 2*bad + 2*cost + arch + old := by omega

#print axioms oldOrder
#print axioms simpleMass
#print axioms budget
end CyclotomicOrderSieve
