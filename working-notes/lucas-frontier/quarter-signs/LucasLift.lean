import LayerPrimitive
open LayerPrimitive
namespace LucasLift
variable {P Q : Int} {r : Nat}

/-- Exact addition, including d=0. -/
theorem step (j d : Nat) : U P Q (j+d) =
    U P Q j * U P Q (d+1) + U P Q d * (U P Q (j+1)-P*U P Q j) := by
  cases j with
  | zero => simp [U]
  | succ j =>
    rw [Nat.add_right_comm j 1 d,addition,recU j]
    grind

/-- First-order expansion at a zero of the sequence. -/
theorem linear (P Q : Int) (d k : Nat) :
    let a := U P Q d
    let b := U P Q (d+1)
    ∃ l x y : Int, U P Q (d*k) = a*l ∧
      U P Q (d*k+1) = b^k + a*x ∧ l*b = (k:Int)*b^k + a*y := by
  dsimp only
  induction k with
  | zero => exact ⟨0,0,0,by simp [U]⟩
  | succ k ih =>
    obtain ⟨l,x,y,h,k1,k2⟩ := ih
    let a := U P Q d
    let b := U P Q (d+1)
    refine ⟨l*b+(b^k+a*x)-P*a*l, x*b-Q*a*l, (y+x-P*l)*b, ?_, ?_, ?_⟩
    · rw [Nat.mul_succ, step, h,k1]
      unfold a b
      grind
    · rw [Nat.mul_succ, addition,h,k1,Int.pow_succ]
      unfold a b
      grind
    · rw [Int.pow_succ,Int.natCast_add,Int.natCast_one]
      unfold a b
      grind

theorem lift (hr : Prime r) (hd : ∀ i, (r:Int) ∣ U P Q i → ¬ (r:Int) ∣ U P Q (i+1))
    {d k : Nat} (h : (r:Int) ∣ U P Q d) (hk : ¬ r ∣ k) :
    ∃ l : Nat, (U P Q (d*k)).natAbs = (U P Q d).natAbs*l ∧ ¬ r ∣ l := by
  obtain ⟨l,x,y,eq,_,ly⟩ := linear P Q d k
  refine ⟨l.natAbs, by rw [eq, Int.natAbs_mul], ?_⟩
  intro u
  have hl := Int.dvd_trans (cast_dvd.mp u) (Int.dvd_mul_right l (U P Q (d+1)))
  rw [ly] at hl
  have t := Int.dvd_sub hl (Int.dvd_trans h (Int.dvd_mul_right _ y))
  rw [Int.add_sub_cancel] at t
  rcases hr.zsplit t with w|w
  · exact hk (by simpa only [Int.natAbs_natCast] using cast_dvd.mpr w)
  apply hr.powfree (fun div => hd _ h (cast_dvd.mp div)) k
  rw [← Int.natAbs_pow,cast_dvd]
  exact w

#print axioms lift
end LucasLift
