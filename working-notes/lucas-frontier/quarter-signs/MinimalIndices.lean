import PowerDescent
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive

def repeatedBases : List ℕ :=
  [32,36,40,44,45,48,49,50,52,54,56,60,63,75,81,90,
    98,121,125,147,150,169,242,289,338,361,529,841]

/-- No square factor can be peeled while staying above 30. -/
def MinimalIndex (n : ℕ) : Prop :=
  30 < n ∧ ∀ q m : ℕ, Nat.Prime q → q ∣ m → n = q*m → m ≤ 30

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private theorem table : ∀ q m : Fin 31, primeTest q.val = true →
    q.val ∣ m.val → 30 < q.val*m.val → (4 ∣ q.val*m.val → q.val*m.val ≤ 60) →
    q.val*m.val ∈ repeatedBases := by decide +kernel

theorem minimal_shape {n : ℕ} (small : MinimalIndex n) :
    Squarefree n ∨ n ∈ repeatedBases := by
  by_cases sf : Squarefree n
  · exact .inl sf
  right
  rw [Nat.squarefree_iff_prime_squarefree] at sf
  push Not at sf
  obtain ⟨q,pr,h⟩ := sf
  obtain ⟨l,e⟩ := h
  rw [mul_assoc] at e
  let m := q*l
  have qm : q ∣ m := dvd_mul_right _ _
  have ml := small.2 q m pr qm e
  have pm : 0 < m := Nat.pos_of_dvd_of_pos ⟨q, e.trans (mul_comm _ _)⟩
    (lt_trans (by decide : 0 < 30) small.1)
  have ql := (Nat.le_of_dvd pm qm).trans ml
  have h4 (f : 4 ∣ n) : n ≤ 60 := by
    obtain ⟨k,ek⟩ := f
    have a : n = 2*(2*k) := by omega
    have b := small.2 2 (2*k) Nat.prime_two (dvd_mul_right _ _) a
    omega
  rw [e] at h4 ⊢
  exact table ⟨q,Nat.lt_succ_of_le ql⟩ ⟨m,Nat.lt_succ_of_le ml⟩
    ((primeTest_iff _).mpr (Nat.prime_def.mp pr)) qm (e ▸ small.1) h4

/-- Every failure above 30 descends to a failure at a divisor with
exactly the same prime support. The coefficients can change. -/
theorem descendFailure {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 30 < n)
    (bad : ¬HasWitness P Q n) :
    ∃ (A B : ℤ) (l : ℕ), Admissible A B ∧ MinimalIndex l ∧ l ∣ n ∧
      (∀ p, Nat.Prime p → (p ∣ l ↔ p ∣ n)) ∧ ¬HasWitness A B l := by
  induction n using Nat.strong_induction_on generalizing P Q with
  | h n ih =>
    by_cases minimal : MinimalIndex n
    · exact ⟨P,Q,n,hp,minimal,dvd_refl _,fun _ _ => Iff.rfl,bad⟩
    have peel := mt (And.intro hn) minimal
    push Not at peel
    obtain ⟨q,m,pr,qm,eq,hm⟩ := peel
    have supp (p) (pp : Nat.Prime p) (d : p ∣ q) : p ∣ m :=
      (show p = q from (Nat.prime_def.mp pr).2 p d |>.resolve_left pp.ne_one) ▸ qm
    have less : m < n := by
      rw [eq]
      exact lt_mul_of_one_lt_left (by omega) pr.one_lt
    rw [eq] at bad
    have fail := mt (powerOdd hp pr.pos (by omega : 1 < m) supp).mpr bad
    obtain ⟨A,B,l,ab,s,d,w,no⟩ := ih m less (powerPair hp pr.pos).1 hm fail
    rw [eq]
    refine ⟨A,B,l,ab,s,dvd_trans d (dvd_mul_left _ _),?_,no⟩
    intro p pp
    rw [w p pp, pp.dvd_mul]
    exact ⟨Or.inr,fun h => h.elim (supp p pp) id⟩

#print axioms minimal_shape
#print axioms descendFailure
end Granville
