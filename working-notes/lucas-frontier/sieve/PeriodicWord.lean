import PeriodicFilter
/-! The word of length L sums the translates with offsets
0, -1, 1, -2, 2, ... through the first L entries, in increasing order of offset. -/
namespace FirstPrimes.PeriodicFilter
open Finset

def word (a L : ℕ) (y : ℤ) : Bit :=
  ∑ i ∈ range L, unitBit a (y-↑(L/2)+i)

def edge (a L : ℕ) (y : ℤ) : Bit :=
  unitBit a (y-↑(L/2)+L) - unitBit a (y-↑(L/2))

variable {a L M : ℕ}

theorem diff (a L : ℕ) (y : ℤ) :
    word a L (y+1) - word a L y = edge a L y := by
  rw [word,word,← sum_sub_distrib]
  have e := sum_range_sub (fun i : ℕ => unitBit a (y-↑(L/2)+i)) L
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero] at e
  rw [edge, ← e]
  apply sum_congr rfl
  intro i _
  rw [show y+1-↑(L/2)+(i:ℤ)=y-↑(L/2)+(i+1:ℤ) by omega]

theorem reflects (a L : ℕ) (y : ℤ) :
    edge a L (-(↑(L%2):ℤ)-y) = - edge a L y := by
  have ev (x : ℤ) : unitBit a (-x) = unitBit a x := by simp [unitBit]
  rw [edge,edge,neg_sub,
    show -(↑(L%2):ℤ)-y-↑(L/2)+↑L = -(y-↑(L/2)) by omega,
    show -(↑(L%2):ℤ)-y-↑(L/2) = -(y-↑(L/2)+↑L) by omega,ev,ev]

lemma edge_equal (c : Bit) (agree : ∀ y, word a L y = word a M y + c) :
    ∀ y, edge a L y = edge a M y := by
  intro y
  rw [← diff,← diff,agree,agree,add_sub_add_right_eq_sub]

lemma refl_period (eq : ∀ y, edge a L y = edge a M y) (other : L%2 ≠ M%2) :
    ∀ y, edge a L (y+1) = edge a L y := by
  have t (y : ℤ) : edge a L (-(↑(M%2):ℤ)-y) = - edge a L y := by
    rw [eq,eq y,reflects]
  intro y
  by_cases e : L%2=0
  · rw [show y+1 = -(↑(L%2):ℤ)-(-(↑(M%2):ℤ)-y) by omega,reflects,t,neg_neg]
  · rw [show y+1 = -(↑(M%2):ℤ)-(-(↑(L%2):ℤ)-y) by omega,t,reflects,neg_neg]

lemma no_edge_period (ha : Squarefree a) (big : 2<a) (pos : 0<L) (lt : L<a)
    (h : ∀ y, edge a L (y+1) = edge a L y) : False := by
  apply mixed (j:=1) (k:=L) ha
    (fun d => by have := Nat.le_of_dvd (by decide : 0<2*1) d; omega)
    (fun d => by have := Nat.le_of_dvd pos d; omega)
  intro x
  have eq := h (x+↑(L/2))
  simp only [edge] at eq
  rw [show x+↑(L/2)+1-↑(L/2)=x+1 by omega,add_sub_cancel_right] at eq
  exact eq

lemma matching_parity (ha : Squarefree a) (lt : L<M) (le : M≤a)
    (gap : M-L<a) (same : L%2=M%2) (eq : ∀ y, edge a L y = edge a M y) : False := by
  let j := M/2-L/2
  let k := M/2-L/2+L
  have hj : 0<2*j := by unfold j; omega
  have hk : 0<k := by unfold k; omega
  apply mixed (j:=j) (k:=k) ha
    (fun d => by have := Nat.le_of_dvd hj d; unfold j at *; omega)
    (fun d => by have := Nat.le_of_dvd hk d; unfold k at *; omega)
  intro x
  have he := eq (x+↑(M/2))
  simp only [edge] at he
  rw [show x+↑(M/2)-↑(L/2)=(x+j:ℤ) by unfold j;omega,
    show x+(j:ℤ)+↑L=x+(k:ℤ) by unfold j k; omega,add_sub_cancel_right,
    show x+↑M=x+(j:ℤ)+↑k by unfold j k; omega] at he
  exact (by decide : ∀ b c d e : Bit, b-c=d-e → d-c=b-e) _ _ _ _ he

/-- Ordered uniqueness even modulo a constant. No analytic or
number-field hypothesis is needed. -/
theorem ordered (ha : Squarefree a) (big : 2<a) (lt : L<M) (le : M≤a)
    (c : Bit) (agree : ∀ y, word a L y = word a M y + c) :
    L=0 ∧ M=a := by
  have eq := edge_equal c agree
  by_contra! h
  by_cases e : L%2=M%2
  · exact matching_parity ha lt le (by omega) e eq
  by_cases l0 : L=0
  · exact no_edge_period ha big (by omega : 0<M) (by omega)
      (refl_period (fun y => (eq y).symm) (Ne.symm e))
  exact no_edge_period ha big (by omega : 0<L) (by omega) (refl_period eq e)

#print axioms diff
#print axioms reflects
#print axioms ordered
end FirstPrimes.PeriodicFilter
