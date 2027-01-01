import Std

/-! Necessary number of colors for all exponents, with natural representatives. -/
namespace Reachable

theorem cover (k a x : Nat) (ha : a % 3 ≠ 0) :
    ∃ j, j*a % 3^k = x % 3^k := by
  induction k with
  | zero => exact ⟨0, by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    have pos : 0 < 3^k := Nat.pow_pos (by decide)
    let c := j*a / 3^k
    let d := x / 3^k
    have solve : ∃ t, (c + t*a)%3 = d%3 := by
      by_cases e : c%3 = d%3
      · exact ⟨0, by simpa using e⟩
      by_cases h : (c+a)%3 = d%3
      · exact ⟨1, by simpa using h⟩
      refine ⟨2, ?_⟩
      have hm (z : Nat) : z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 := by omega
      rw [Nat.add_mod] at h
      rw [Nat.add_mod, Nat.mul_mod]
      rcases hm a with ea | ea | ea <;> rcases hm c with ec | ec | ec <;>
        simp [ea, ec] at h e ha ⊢ <;> omega
    obtain ⟨t,ht⟩ := solve
    refine ⟨j + 3^k*t, ?_⟩
    rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mod_mul, Nat.mod_mul (x := x),
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ pos, hj, ht]

variable {α : Type}

def Proper (k : Nat) (f : Nat → α) : Prop :=
  (∀ x, f (x % 3^k) = f x) ∧
  (∀ a j, a % 3^k ≠ 0 → f (j*a) ≠ f ((j+1)*a))

theorem Proper.separate {k : Nat} {f : Nat → α}
    (hf : Proper (k+1) f) (x y : Nat) (hxy : x%3 ≠ y%3) : f x ≠ f y := by
  let n := 3^(k+1)
  let a := y + n*x - x
  have he : x+a = y+n*x := by
    have h : x ≤ n*x := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide))
    unfold a
    omega
  have hu : a%3 ≠ 0 := by
    have h : (x+a)%3 = y%3 := by
      rw [he]
      unfold n
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left]
    omega
  have ha : a%n ≠ 0 := by
    unfold n
    rw [Nat.pow_succ', Nat.mod_mul]
    omega
  obtain ⟨j,hj⟩ := cover (k+1) a x hu
  have hz : ((j+1)*a)%n = y%n := by
    change (j*a)%n = x%n at hj
    rw [Nat.add_mul, Nat.one_mul, ← Nat.mod_add_mod, hj, Nat.mod_add_mod, he,
      Nat.add_mul_mod_self_left]
  have e := hf.2 a j ha
  rw [← hf.1 (j*a), ← hf.1 ((j+1)*a), hj, hz, hf.1, hf.1] at e
  exact e

theorem Proper.restrict {k : Nat} {f : Nat → α}
    (hf : Proper (k+1) f) : Proper k (fun x => f (3*x)) := by
  constructor
  · intro x
    simpa only [Nat.pow_succ', Nat.mul_mod_mul_left] using hf.1 (3*x)
  · intro a j ha
    have h : (3*a)%3^(k+1) ≠ 0 := by
      rw [Nat.pow_succ', Nat.mul_mod_mul_left]
      omega
    simpa only [Nat.mul_left_comm j 3, Nat.mul_left_comm (j+1) 3] using hf.2 (3*a) j h

theorem lower {k : Nat} {f : Nat → α} (hf : Proper k f) :
    ∃ l : List α, l.Nodup ∧ l.length = 2*k+1 ∧ ∀ c ∈ l, ∃ x, f x = c := by
  induction k generalizing f with
  | zero => exact ⟨[f 0],by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨l,hn,hl,hu⟩ := ih hf.restrict
    have outside (x : Nat) (hx : x%3 ≠ 0) : f x ∉ l := by
      intro h
      obtain ⟨y,hy⟩ := hu (f x) h
      exact hf.separate x (3*y) (by omega) hy.symm
    refine ⟨f 1 :: f 2 :: l, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons]
      exact ⟨fun h => h.elim (hf.separate 1 2 (by decide)) (outside 1 (by decide)),
        outside 2 (by decide), hn⟩
    · simp only [List.length_cons]; omega
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with h | h | h
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
      · obtain ⟨y,hy⟩ := hu c h
        exact ⟨3*y,hy⟩

end Reachable

namespace Reachable

theorem top_step (k a : Nat) (h : a % 3^(k+1) ≠ 0) :
    ∃ j, (j*a)%3^(k+1) = 3^k % 3^(k+1) := by
  induction k generalizing a with
  | zero => exact cover 1 a 1 h
  | succ k ih =>
    by_cases ha : a%3 = 0
    · obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero ha
      rw [Nat.pow_succ', Nat.mul_mod_mul_left] at h
      obtain ⟨j,hj⟩ := ih u (by omega)
      refine ⟨j,?_⟩
      rw [Nat.mul_left_comm, Nat.pow_succ', Nat.mul_mod_mul_left, hj]
      rw [Nat.pow_succ', Nat.mul_mod_mul_left]
    · exact cover _ _ _ ha

end Reachable

#print axioms Reachable.lower
#print axioms Reachable.top_step
