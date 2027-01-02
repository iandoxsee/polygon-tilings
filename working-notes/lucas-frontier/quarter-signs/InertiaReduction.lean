import TraceScreen

namespace Granville.InertiaReduction

/-- If the only fixed vector of an operator of 2-power order is zero,
the whole group of exponent two vanishes. Work inside any stable subgroup. -/
theorem fixed_test {A : Type*} [AddCommGroup A] (S : AddSubgroup A)
    (two : ∀ x : A, x + x = 0) (f : A →+ A) (stable : ∀ x ∈ S, f x ∈ S)
    (detect : ∀ x ∈ S, f x = x → x = 0)
    (n : ℕ) (x : A) (hx : x ∈ S) (h : f^[2^n] x = x) : x = 0 := by
  induction n generalizing x with
  | zero => exact detect x hx (by simpa using h)
  | succ n ih =>
    rw [pow_succ, mul_two, Function.iterate_add_apply] at h
    have hs (i : ℕ) : f^[i] x ∈ S := by
      induction i with
      | zero => exact hx
      | succ i hi => rw [Function.iterate_succ_apply']; exact stable _ hi
    have add (i : ℕ) (a b : A) : f^[i] (a + b) = f^[i] a + f^[i] b := by
      induction i with
      | zero => rfl
      | succ i hi => simp only [Function.iterate_succ_apply', hi, map_add]
    have hzero := ih (f^[2^n] x + x) (S.add_mem (hs _) hx)
      (by rw [add, h, add_comm])
    have small : f^[2^n] x = x :=
      add_right_cancel (hzero.trans (two x).symm)
    exact ih x hx small

/-- A sign in a projective cocycle disappears in the quotient by a
commuting field automorphism. No choices of compatible roots are needed. -/
theorem quotient_cocycle {F G : Type*} [Field F] [Group G]
    (act : G →* (F ≃+* F)) (k : F ≃+* F)
    (comm : ∀ g x, act g (k x) = k (act g x))
    (w : F) (hw : w ≠ 0) (b : G → F)
    (root : ∀ g, (b g)^2 = act g w / w) (g h : G) :
    b (g*h) / k (b (g*h)) =
    b g / k (b g) * act g (b h / k (b h)) := by
  have hg : act g w ≠ 0 := (map_ne_zero_iff _ (act g).injective).mpr hw
  have e : (b (g*h))^2 = (b g * act g (b h))^2 := by
    rw [root, mul_pow, root, ← map_pow, root, map_div₀, map_mul]
    change act g (act h w) / w = act g w / w * (act g (act h w) / act g w)
    field_simp
  rw [map_div₀,comm, ← mul_div_mul_comm, ← map_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq | eq
  · rw [eq]
  · rw [eq,map_neg,neg_div_neg_eq]

/-- The fixed part of a norm-zero triple in exponent two vanishes. -/
theorem three_test {A : Type*} [AddCommGroup A] (k : A →+ A)
    (x : A) (two : x+x=0) (norm : x+k x+k (k x)=0)
    (fixed : k x = x) : x = 0 := by
  simpa only [fixed,two,zero_add] using norm

#print axioms fixed_test
#print axioms quotient_cocycle
#print axioms three_test
end Granville.InertiaReduction
