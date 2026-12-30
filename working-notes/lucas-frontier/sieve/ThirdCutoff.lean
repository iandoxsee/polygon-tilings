import FirstPrimes.AllSigns

/- The upper sixth is the disjoint union of the upper third and its
   preimage under doubling, on unit representatives in the lower half. -/
namespace FirstPrimes.ThirdCutoff
open Finset FirstPrimes.SignAudit FirstPrimes.AllSigns

def part (m : ℕ) (x : ℤ) (double : Bool) : ZMod 2 :=
  ↑(∑ j ∈ range m with m.Coprime j ∧ m < 6*j ∧ 2*j < m ∧
      (if double then 3*j < m else m < 3*j), x*(j:ℤ)/(m:ℤ))

theorem split (m : ℕ) (big : 5 < m) (x : ℤ) :
    interval m x = part m x true + part m x false := by
  let S := (range m).filter (fun j => m.Coprime j ∧ m < 6*j ∧ 2*j < m)
  have eq : S.filter (fun j => ¬ 3*j < m) = S.filter (fun j => m < 3*j) := by
    ext j
    simp only [mem_filter]
    by_cases e : m = 3*j
    · have no : j ∉ S := by
        intro hj
        have c := (mem_filter.mp hj).2.1
        rw [e] at c
        have p : j.Coprime j := c.of_dvd_left (dvd_mul_left j 3)
        have : j = 1 := by simpa [Nat.Coprime] using p
        omega
      simp only [no, false_and]
    · exact and_congr_right (fun _ => by omega)
  unfold interval part
  simp only [↓reduceIte, Bool.false_eq_true, ← Int.cast_add]
  have aux := sum_filter_add_sum_filter_not S (fun j => 3*j < m)
    (fun j => x*(j:ℤ)/(m:ℤ))
  rw [eq] at aux
  simpa only [S,filter_filter,and_assoc] using congrArg (fun z : ℤ => (z:ZMod 2)) aux.symm

theorem obstruction {m d q : ℕ} [Fact q.Prime] (big : 5 < m) (o : Odd m)
    (top : Top m q) (eq : m=d*q) (hq : 3 < q) (sf : Squarefree m) :
    ¬ ∀ x u : ℤ, Odd x → ¬ (m : ℤ) ∣ x → Odd u → u.natAbs.Coprime m →
      ∀ b : Bool, part m (x*u) b + part m x b = 0 := by
  intro h
  have red : Reduced m := fun p pr _ dv => pr.not_isUnit (sf p dv)
  apply composite big o top eq hq red 0
  intro x u ox nx ou cu
  rw [split m big,split m big,add_add_add_comm,
      h x u ox nx ou cu true,h x u ox nx ou cu false]
  simp

#print axioms split
#print axioms obstruction
end FirstPrimes.ThirdCutoff
