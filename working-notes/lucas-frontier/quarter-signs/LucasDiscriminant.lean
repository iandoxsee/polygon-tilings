import LayerPrimitive
open LayerPrimitive
namespace LucasDiscriminant
variable {P Q : Int} {r n : Nat}

theorem repeated (P Q : Int) (n : Nat) :
    ∃ y : Int, (2:Int)^n * U P Q (n+1) =
      ((n:Int)+1)*P^n + (P^2-4*Q)*y := by
  match n with
  | 0 => exact ⟨0,by simp [U]⟩
  | 1 => exact ⟨0,by simp [U]; grind⟩
  | n+2 =>
    obtain ⟨a,h⟩ := repeated P Q n
    obtain ⟨b,j⟩ := repeated P Q (n+1)
    refine ⟨2*P*b - 4*Q*a + ((n:Int)+1)*P^n,?_⟩
    rw [recU (n+1)]
    rw [Int.pow_succ,Int.pow_succ P] at j
    rw [Int.pow_succ,Int.pow_succ,Int.pow_succ P,Int.pow_succ P]
    simp only [Int.natCast_add,Int.natCast_one] at j ⊢
    grind

def Coprime (P Q : Int) : Prop :=
  ∀ p, Prime p → (p:Int) ∣ P → ¬(p:Int) ∣ Q

theorem odd_free (hr : Prime r) (p : (r:Int) ∣ P) (q : ¬(r:Int) ∣ Q)
    (k : Nat) : ¬(r:Int) ∣ U P Q (2*k+1) := by
  induction k with
  | zero =>
    intro h
    rw [U,←cast_dvd] at h
    exact Nat.ne_of_gt hr.1 (Nat.eq_one_of_dvd_one h)
  | succ k ih =>
    intro h
    rw [show 2*(k+1)+1=2*k+1+2 by omega,recU] at h
    have v := Int.dvd_sub (Int.dvd_trans p (Int.dvd_mul_right _ (U P Q (2*k+1+1)))) h
    rw [Int.sub_sub_self] at v
    exact (hr.zsplit v).elim q ih

theorem away (hr : Prime r) (cp : Coprime P Q)
    (hn : 0 < n) (off : ¬r ∣ n) (z : (r:Int) ∣ U P Q n) :
    ¬ (r:Int) ∣ P^2-4*Q := by
  intro hd
  by_cases two : r=2
  · subst r
    have four : (2:Int) ∣ 4*Q := Int.dvd_trans (by decide : (2:Int) ∣ 4) (Int.dvd_mul_right _ _)
    have pp := Int.dvd_add hd four
    rw [Int.sub_add_cancel,show P^2=P*P by grind] at pp
    have p := (hr.zsplit pp).elim id id
    have j := odd_free hr p (cp 2 hr p) (n/2)
    rw [Nat.dvd_iff_mod_eq_zero] at off
    rw [show 2*(n/2)+1=n by omega] at j
    exact j z
  have nottwo : ¬ (r:Int) ∣ 2 := by
    rw [←cast_dvd]
    change ¬ r ∣ 2
    intro d
    have := Nat.le_of_dvd (by decide : 0<2) d
    have := hr.1
    omega
  have p : ¬(r:Int) ∣ P := by
    intro h
    have v := Int.dvd_sub (Int.dvd_trans h (Int.dvd_mul_right _ P)) hd
    rw [show P*P-(P^2-4*Q)=2*(2*Q) by grind] at v
    exact cp _ hr h ((hr.zsplit ((hr.zsplit v).resolve_left nottwo)).resolve_left nottwo)
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨y,hy⟩ := repeated P Q n
    have a := Int.dvd_trans z (Int.dvd_mul_left ((2:Int)^n) _)
    rw [hy] at a
    have b := Int.dvd_sub a (Int.dvd_trans hd (Int.dvd_mul_right _ y))
    rw [Int.add_sub_cancel] at b
    rcases hr.zsplit b with u|u
    · apply off
      exact Int.ofNat_dvd.mp (by simpa using u)
    apply hr.powfree (fun d => p (cast_dvd.mp d)) n
    rw [←Int.natAbs_pow,cast_dvd]
    exact u

theorem ramified (hr : Prime r) (cp : Coprime P Q)
    (hd : (r:Int) ∣ P^2-4*Q) (i : Nat) :
    (r:Int) ∣ U P Q i ↔ r ∣ i := by
  constructor
  · intro z
    by_cases h : i = 0
    · simp [h]
    exact Classical.byContradiction fun no => away hr cp (by omega) no z hd
  by_cases two : r=2
  · subst r
    have four : (2:Int) ∣ 4*Q := Int.dvd_trans (by decide : (2:Int) ∣ 4) (Int.dvd_mul_right _ _)
    have pp := Int.dvd_add hd four
    rw [Int.sub_add_cancel,show P^2=P*P by grind] at pp
    have p := (hr.zsplit pp).elim id id
    rintro ⟨k,rfl⟩
    induction k with
    | zero => simp [U]
    | succ k ih =>
      rw [Nat.mul_succ,recU]
      exact Int.dvd_sub (Int.dvd_trans p (Int.dvd_mul_right _ _))
        (Int.dvd_trans ih (Int.dvd_mul_left _ _))
  cases i with
  | zero => simp [U]
  | succ i =>
    intro z
    have nat : (r:Int) ∣ (i:Int)+1 := by simpa using Int.ofNat_dvd.mpr z
    obtain ⟨y,hy⟩ := repeated P Q i
    have h : (r:Int) ∣ (2:Int)^i * U P Q (i+1) := by
      rw [hy]
      exact Int.dvd_add (Int.dvd_trans nat (Int.dvd_mul_right _ _))
        (Int.dvd_trans hd (Int.dvd_mul_right _ _))
    apply (hr.zsplit h).resolve_left
    intro w
    have nt : ¬r ∣ 2 := by
      intro d
      have := Nat.le_of_dvd (by decide : 0<2) d
      have := hr.1
      omega
    have t := cast_dvd.mpr w
    rw [Int.natAbs_pow] at t
    exact hr.powfree nt i t

theorem consecutive (hr : Prime r) (cp : Coprime P Q) (i : Nat)
    (a : (r:Int) ∣ U P Q i) : ¬(r:Int) ∣ U P Q (i+1) := by
  by_cases hd : (r:Int) ∣ P^2-4*Q
  · intro b
    have z := Nat.dvd_sub ((ramified hr cp hd _).mp b) ((ramified hr cp hd _).mp a)
    rw [Nat.add_sub_cancel_left] at z
    exact Nat.ne_of_gt hr.1 (Nat.eq_one_of_dvd_one z)
  exact adj hr hd i a

#print axioms ramified
#print axioms away
end LucasDiscriminant
