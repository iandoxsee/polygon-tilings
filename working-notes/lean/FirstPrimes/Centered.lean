import FirstPrimes.VanishingBridge

/-! An elementary route to the four-term law. -/
namespace FirstPrimes.Centered
open FirstPrimes.SawMove FirstPrimes.TripleLift FirstPrimes.DirectMove Finset

def P (x : ℚ) := Int.fract x * (1 - Int.fract x)
def u (x : ℚ) := A (2*x) - A x

theorem pm (x : ℚ) (n : ℤ) : P (x+n) = P x := by simp [P]

theorem centered (x : ℚ) (h : Int.fract x ≠ 1/2) :
    -1/2 < u x ∧ u x < 1/2 ∧ (∃ n : ℤ, x - u x = n) ∧
    2*(u x)^2 = 2*P x - P (2*x) := by
  have hn := Int.fract_nonneg x
  have ht := Int.fract_lt_one x
  have he := Int.fract_add x x
  obtain ⟨n,en⟩ := he
  rw [← two_mul] at en
  have hn' := Int.fract_nonneg (2*x)
  have ht' := Int.fract_lt_one (2*x)
  have fl := Int.floor_add_fract x
  unfold u A P
  by_cases hz : Int.fract x = 0
  · have e : n = 0 := by
      have hh : (0:ℚ) ≤ n ∧ (n:ℚ) < 1 := by constructor <;> linarith
      have hh' : (0:ℤ) ≤ n ∧ n < 1 := by exact_mod_cast hh
      omega
    have e' : Int.fract (2*x) = 0 := by rw [e,Int.cast_zero] at en;linarith
    rw [hz,e']
    refine ⟨by norm_num,by norm_num,⟨⌊x⌋,by norm_num;linarith⟩,by norm_num⟩
  rw [if_neg hz]
  rcases lt_or_gt_of_ne h with lt|gt
  · have b : -1 < (n:ℚ) ∧ (n:ℚ) < 1 := by constructor <;> linarith
    have c : -1 < n ∧ n < 1 := by exact_mod_cast b
    rw [show n = 0 by omega,Int.cast_zero] at en
    have e : Int.fract (2*x) = 2*Int.fract x := by linarith
    rw [e,if_neg (mul_ne_zero (by norm_num) hz)]
    exact ⟨by linarith,by linarith,⟨⌊x⌋,by linarith⟩,by ring⟩
  · have b : -2 < (n:ℚ) ∧ (n:ℚ) < 0 := by constructor <;> linarith
    have c : -2 < n ∧ n < 0 := by exact_mod_cast b
    rw [show n = -1 by omega,Int.cast_neg,Int.cast_one] at en
    have e : Int.fract (2*x) = 2*Int.fract x-1 := by linarith
    rw [e,if_neg (by linarith : 2*Int.fract x-1 ≠ 0)]
    exact ⟨by linarith,by linarith,⟨⌊x⌋+1,by push_cast;linarith⟩,by ring⟩

theorem diff (x y : ℚ) (hx : Int.fract x ≠ 1/2) (hy : Int.fract y ≠ 1/2) :
    2*(u x-u y)*A (x-y) = (u x-u y)^2 - P (x-y) := by
  obtain ⟨a,b,⟨m,hm⟩,_⟩ := centered x hx
  obtain ⟨c,d,⟨n,hn⟩,_⟩ := centered y hy
  have h : Int.fract (x-y) = Int.fract (u x-u y) :=
    Int.fract_eq_fract.mpr ⟨m-n,by push_cast;linarith⟩
  unfold A P
  rw [h]
  rcases lt_trichotomy (u x) (u y) with lt|eq|gt
  · have e : Int.fract (u x-u y) = u x-u y+1 := by
      rw [← Int.fract_add_one,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    rw [e,if_neg (by linarith : u x-u y+1 ≠ 0)]
    ring
  · simp [eq]
  · rw [Int.fract_eq_self.mpr (show 0 ≤ u x-u y ∧ u x-u y < 1 by constructor <;> linarith),
        if_neg (by linarith : u x-u y ≠ 0)]
    ring

theorem point (x y : ℚ) (hx : Int.fract x ≠ 1/2) (hy : Int.fract y ≠ 1/2) :
    4*(A x*A y - A x*A (2*y) + (A y*A x - A y*A (2*x)) +
       (A (x-y)*A y - A (x-y)*A (2*y)) - (A (x-y)*A x - A (x-y)*A (2*x))) =
    2*P x+2*P y-P (2*x)-P (2*y)-2*P (x-y) + 4*(A x*A y-A (2*x)*A (2*y)) := by
  have e := diff x y hx hy
  have f := (centered x hx).2.2.2
  have g := (centered y hy).2.2.2
  unfold u at e f g
  linear_combination 2*e + f + g

theorem half (v : ℕ) (odd : Odd v) (c : ℤ) (i : ℕ) :
    Int.fract (c * (i/(v:ℚ))) ≠ 1/2 := by
  obtain ⟨q,hq⟩ := odd
  intro he
  obtain ⟨_,_,m,hm⟩ := Int.fract_eq_iff.mp he
  have nz : (v:ℚ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
  field_simp at hm
  have hh : 2*c*(i:ℤ) - v = 2*m*v := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith
  rw [hq] at hh
  push_cast at hh
  ring_nf at hh
  omega

def moment (v : ℕ) (c : ℤ) : ℚ := v * ∑ i ∈ range v, P (c * (i/(v:ℚ)))

def delta (v : ℕ) (c d : ℤ) := D v c d - D v c (2*d)

theorem sum_point (v : ℕ) [NeZero v] (odd : Odd v) (c d : ℤ) :
    4*(delta v c d + delta v d c + delta v (c-d) d - delta v (c-d) c) =
    2*moment v c + 2*moment v d - moment v (2*c) - moment v (2*d) -
    2*moment v (c-d) := by
  have eq := sum_congr (s₁ := range v) rfl (fun i _ =>
    point _ _ (half v odd c i) (half v odd d i))
  have cop : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by obtain ⟨q,hq⟩ := odd;omega)
  have e := scale 2 v cop c d
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at eq
  unfold delta moment D
  unfold D at e
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_sub,sub_mul,mul_assoc] at e ⊢
  linear_combination (v:ℚ)*eq - 4*e

end FirstPrimes.Centered
