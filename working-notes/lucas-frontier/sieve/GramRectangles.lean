import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-! Translation invariance makes an off-diagonal additive rectangle a
character plus a constant. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.OddOrbit
variable {G F : Type*} [Group G] [AddCommGroup F]

theorem off_diagonal_character
    (room : ∀ a b c : G, ∃ z, z ≠ a ∧ z ≠ b ∧ z ≠ c)
    (two : ∀ x : F, x+x=0) (M : G → G → F)
    (sym : ∀ i j, M i j=M j i) (inv : ∀ a i j, M (a*i) (a*j)=M i j)
    (rect : ∀ i j k l, i≠j → k≠l → k≠i → k≠j → l≠i → l≠j →
      M i k - M j k = M i l - M j l) :
    ∃ (C : F) (χ : G → F), χ 1=0 ∧ (∀ i j, χ (i*j)=χ i+χ j) ∧
      (∀ i j, i ≠ j → M i j=C+χ i+χ j) := by
  classical
  have room2 := room
  choose z hz using room2
  let χ (i : G) := M i (z 1 i i) - M 1 (z 1 i i)
  have one : χ 1 = 0 := sub_self _
  have diff (i x : G) (h : x≠1) (hx : x≠i) : χ i=M i x-M 1 x := by
    by_cases hi : i=1
    · rw [hi,one,sub_self]
    by_cases he : z 1 i i=x
    · simp only [χ,he]
    exact rect _ _ _ _ hi he (hz 1 i i).2.1 (hz 1 i i).1 hx h
  have add (i j : G) : χ (i*j)=χ i+χ j := by
    obtain ⟨x,h1,h2,h3⟩ := room 1 i (i*j)
    let y := i⁻¹*x
    have hy : i*y=x := mul_inv_cancel_left i x
    have ny : y ≠ 1 := fun e => h2 (by rw [← hy,e,mul_one])
    have nj : y ≠ j := fun e => h3 (by rw [← hy,e])
    have hj := inv i j y
    have hi := inv i 1 y
    rw [hy] at hj
    rw [hy,mul_one] at hi
    rw [diff (i*j) x h1 h3,diff i x h1 h2,diff j y ny nj,← hj,← hi]
    abel
  obtain ⟨a,ha,_⟩ := room 1 1 1
  let C := M 1 a - χ a
  have base (j : G) (hj : j≠1) : M 1 j = C + χ j := by
    dsimp [C]
    by_cases he : j=a
    · rw [he,sub_add_cancel]
    rw [diff a j hj he,diff j a ha (Ne.symm he),sym j a]
    abel
  refine ⟨C,χ,one,add,?_⟩
  intro i j hij
  have ne : i⁻¹*j≠1 := fun e => hij (inv_mul_eq_one.mp e)
  have hi : χ i⁻¹=χ i := by
    have h := add i⁻¹ i
    rw [inv_mul_cancel,one] at h
    exact add_right_cancel (h.symm.trans (two _).symm)
  rw [← inv i⁻¹ i j,inv_mul_cancel,base _ ne,add,hi,add_assoc]
end FirstPrimes.OddOrbit
#print axioms FirstPrimes.OddOrbit.off_diagonal_character
