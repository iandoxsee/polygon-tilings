import Disk35

open LayerPrimitive
namespace Granville.Benchmark36

/-- The reciprocal chart, defined directly by the normalized recurrence. -/
def value (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n+2 => value t (n+1) - t * value t n

theorem normalize (P Q : ℤ) (hp : P ≠ 0) (n : ℕ) :
    (U P Q (n+1) : ℚ) = (P:ℚ)^n * value ((Q:ℚ)/P^2) (n+1) := by
  have h : (P:ℚ) ≠ 0 := by exact_mod_cast hp
  induction n using Nat.twoStepInduction with
  | zero => simp [U,value]
  | one => simp [U,value]
  | more n a b =>
    rw [recU (n+1),value]
    push_cast
    rw [a,b,pow_succ _ (n+1),pow_succ _ n]
    field_simp

/-- No loss from allowing a rational ordinate. -/
theorem exactChart (P Q : ℤ) (hp : P ≠ 0) (d : ℕ) :
    IsSquare (U P Q (2*d+1)) ↔ IsSquare (value ((Q:ℚ)/P^2) (2*d+1)) := by
  have h : (P:ℚ) ≠ 0 := by exact_mod_cast hp
  rw [← Rat.isSquare_intCast_iff,normalize P Q hp,mul_comm 2 d,pow_mul]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x/(P:ℚ)^d,?_⟩
    rw [div_mul_div_comm,← hx,sq]
    field_simp
  · rintro ⟨x,hx⟩
    exact ⟨(P:ℚ)^d*x,by rw [hx]; ring⟩

theorem away {P Q : ℤ} (cp : IsCoprime P Q) (hq : 3 ∣ Q) : (P : ZMod 3) ≠ 0 := by
  have q : (Q : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hq
  obtain ⟨a,b,h⟩ := cp
  intro p
  have f := congrArg (fun x : ℤ => (x:ZMod 3)) h
  simp [p,q] at f

theorem residue {P Q : ℤ} (hq : 3 ∣ Q) (n : ℕ) :
    (U P Q (n+1) : ZMod 3) = (P:ZMod 3)^n := by
  have q : (Q : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hq
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [recU]
    push_cast
    rw [ih,q,zero_mul,sub_zero,pow_succ']

/-- At three the sign of the root may be chosen to put the point on the
positive sheet. No sign hypothesis on Q or on the discriminant. -/
theorem sheet {P Q m : ℤ} {d : ℕ} (cp : IsCoprime P Q) (hq : 3 ∣ Q)
    (sq : U P Q (2*d+1) = m*m) :
    ∃ a : ℤ, U P Q (2*d+1) = a*a ∧ (a:ZMod 3) = (P:ZMod 3)^d ∧ (a:ZMod 3) ≠ 0 := by
  have h := residue (P:=P) hq (2*d)
  rw [sq,Int.cast_mul,mul_comm 2 d,pow_mul,pow_two] at h
  have k := pow_ne_zero d (away cp hq)
  rcases mul_self_eq_mul_self_iff.mp h with e|e
  · exact ⟨m,sq,e,e.symm ▸ k⟩
  · have a : ((-m:ℤ):ZMod 3) = (P:ZMod 3)^d := by rw [Int.cast_neg,e,neg_neg]
    exact ⟨-m,by rw [neg_mul_neg,sq],a,by rw [a]; exact k⟩

def InDisc (t : ℚ) : Prop :=
  t ≠ 0 ∧ ∃ a b : ℤ, t=(a:ℚ)/b ∧ 3 ∣ a ∧ (b:ZMod 3) ≠ 0

theorem reduction {P Q : ℤ} {p : ℕ} (hp : Nat.Prime p) (large : 30 < p)
    (cp : IsCoprime P Q) (nz : Q ≠ 0) (hq : 3 ∣ Q)
    (exclude : ∀ t, InDisc t → ¬ IsSquare (value t p)) :
    ¬ IsSquare (U P Q p) := by
  have unit := away cp hq
  have h : P ≠ 0 := by intro z; simp [z] at unit
  obtain ⟨d,rfl⟩ := hp.odd_of_ne_two (by omega)
  have k : InDisc ((Q:ℚ)/P^2) := by
    refine ⟨div_ne_zero (by exact_mod_cast nz) (pow_ne_zero _ (by exact_mod_cast h)),
      Q,P^2,by push_cast; rfl,hq,?_⟩
    push_cast
    exact pow_ne_zero _ unit
  exact mt (exactChart P Q h d).mp (exclude _ k)

#print axioms normalize
#print axioms exactChart
#print axioms away
#print axioms residue
#print axioms sheet
#print axioms reduction
end Granville.Benchmark36
