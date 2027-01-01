import SignedScreen
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

set_option maxHeartbeats 3000000 in
/-- First correction to the repeated-root expansion. Scaling by 6 P^2
avoids both division and negative exponents. -/
theorem repeatedSecond (P Q : ℤ) (n : ℕ) :
    ∃ y : ℤ, 6*P^2*2^n*U P Q (n+1) =
      ((n:ℤ)+1)*P^n*(6*P^2+n*((n:ℤ)-1)*(P^2-4*Q)) + (P^2-4*Q)^2*y := by
  match n with
  | 0 => exact ⟨0,by simp [U]⟩
  | 1 => exact ⟨0,by simp [U];ring⟩
  | n+2 =>
    obtain ⟨a,h⟩ := repeatedSecond P Q n
    obtain ⟨b,j⟩ := repeatedSecond P Q (n+1)
    refine ⟨2*P*b - 4*Q*a + ((n:ℤ)+1)*P^n*n*((n:ℤ)-1),?_⟩
    rw [recU (n+1)]
    push_cast at j ⊢
    rw [pow_succ,pow_succ P] at j
    rw [pow_add (2:ℤ), pow_add P]
    linear_combination 2*P*j - 4*Q*h

theorem ramifiedOnce (hp : Admissible P Q) (pr : Nat.Prime r) (big : 6 < r)
    (ram : (r:ℤ) ∣ P^2-4*Q) : (r:ℤ) ∣ U P Q r ∧ ¬(r:ℤ)^2 ∣ U P Q r := by
  have h : LayerPrimitive.Prime r := Nat.prime_def.mp pr
  refine ⟨(LucasDiscriminant.ramified h (admissibleCp hp) ram r).mpr (dvd_refl _),?_⟩
  have free : ¬ (r:ℤ) ∣ P := by
    intro d
    have f := dvd_sub (dvd_pow d (by decide : 2 ≠ 0)) ram
    rw [sub_sub_cancel] at f
    have t := (h.zsplit f).resolve_right (admissibleCp hp r h d)
    have u : r ∣ 4 := by simpa using cast_dvd.mpr t
    have := Nat.le_of_dvd (by decide) u
    omega
  intro high
  obtain ⟨y,e⟩ := repeatedSecond P Q (r-1)
  rw [Nat.sub_add_cancel (by omega),← Nat.cast_succ,show (r-1).succ = r by omega] at e
  have d := dvd_mul_of_dvd_right high (6*P^2*2^(r-1))
  rw [e] at d
  have l := dvd_sub d (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ram 2) y)
  rw [add_sub_cancel_right,mul_assoc (r:ℤ),sq (r:ℤ)] at l
  have hit := (mul_dvd_mul_iff_left (by positivity : (r:ℤ) ≠ 0)).mp l
  have clean (j : ℕ) : ¬(r:ℤ) ∣ P^j := fun u =>
    h.powfree (mt cast_dvd.mp free) j (by simpa only [Int.natAbs_pow] using cast_dvd.mpr u)
  have bad := (h.zsplit hit).resolve_left (clean _)
  have six := dvd_sub bad (dvd_mul_of_dvd_right ram (((r-1:ℕ):ℤ)*(((r-1:ℕ):ℤ)-1)))
  rw [add_sub_cancel_right] at six
  have u : r ∣ 6 := by simpa using cast_dvd.mpr ((h.zsplit six).resolve_right (clean 2))
  exact big.not_ge (Nat.le_of_dvd (by decide) u)

#print axioms ramifiedOnce

def IndexHit (P Q : ℤ) (n r : ℕ) :=
  ReturnAt P Q n r ∨ (Candidate n r ∧ n = r ∧ (r:ℤ) ∣ P^2-4*Q)

lemma IndexHit.cand (h : IndexHit P Q n r) : Candidate n r :=
  h.elim And.left And.left

theorem indexNotSquare (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (en : n = 1*LucasCube.rad s) (cs : Complete n s) (hi : IndexHit P Q n r) :
    ¬ Square (cube P Q 1 s) := by
  rcases hi with h|⟨cand,e,dm⟩
  · exact returnNotSquare hp sf en cs h
  subst r
  have pr := cand.1
  have low : ∀ j, 0 < j → j < 1*LucasCube.rad s → ¬(n:ℤ) ∣ U P Q j := by
    rw [← en]
    intro j hj jl d
    exact Nat.not_dvd_of_pos_of_lt hj jl
      ((LucasDiscriminant.ramified pr (admissibleCp hp) dm _).mp d)
  obtain ⟨b,eb,fb⟩ := top_only pr (by decide : 0<1) (fun j hj => ((cs j).mp hj).1) low
  rw [eb,← en]
  obtain ⟨yes,no⟩ := ramifiedOnce hp (Nat.prime_def.mpr pr) (by omega) dm
  exact odd_nonsquare pr (exact_odd pr (r:=0) ((pr.cancel fb _).mpr (intpow.mpr (by simpa using yes)))
    (mt (pr.cancel fb _).mp (mt intpow.mp no)))

#print axioms indexNotSquare
end Granville
