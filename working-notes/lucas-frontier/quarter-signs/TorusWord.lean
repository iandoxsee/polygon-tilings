import MovingFace
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

variable {F : Type} [Field F] {a b : F}

def torusWord (a b : F) (r : ℕ) (z : F) (w : ℕ) : List ℕ → F
  | [] => ((a^r*z)^w-(b^r/z)^w)/(a^w-b^w)
  | j::s => torusWord a b r z w s * torusWord a b r z (w*j) s

def totalStride (w : ℕ) : List ℕ → ℕ
  | [] => w
  | j::s => totalStride w s + totalStride (w*j) s

lemma changeLeaf (hp : Admissible P Q) (sum : (P:F)=a+b) (mul : (Q:F)=a*b)
    (na : a≠0) (nb : b≠0) (nw : a^w ≠ b^w) (pw : 0<w) (r t : ℕ) :
    (U (V P Q w) (Q^w) (r+4*t):F) =
      ((Q:F)^(t*w))^2 * torusWord a b r ((a/b)^(2*t)) w [] := by
  have eq : (a^w-b^w)*(U (V P Q w) (Q^w) (r+4*t):F) =
      (a^(r+4*t))^w - (b^(r+4*t))^w := by
    rw [← LucasContact.binet a b sum mul w,mul_assoc,← Int.cast_mul,
      ← (powerPair hp pw).2.1,LucasContact.binet a b sum mul,← pow_mul,← pow_mul,
      Nat.mul_comm w]
  have x : a^(r+4*t) = (Q:F)^(2*t)*(a^r*(a/b)^(2*t)) := by
    rw [mul,div_pow,mul_pow,pow_add,show 4*t=2*t+2*t by omega,pow_add a (2*t)]
    field_simp
  have y : b^(r+4*t) = (Q:F)^(2*t)*(b^r/(a/b)^(2*t)) := by
    rw [mul,div_pow,mul_pow,pow_add,show 4*t=2*t+2*t by omega,pow_add b (2*t)]
    field_simp
  apply mul_left_cancel₀ (sub_ne_zero.mpr nw)
  rw [eq,x,y,mul_pow ((Q:F)^(2*t)),mul_pow ((Q:F)^(2*t)),← mul_sub,torusWord,← pow_mul (Q:F) (2*t),← pow_mul (Q:F) (t*w),
      show t*w*2=2*t*w by ring]
  field_simp [sub_ne_zero.mpr nw]

/-- The multiplier is explicitly a square in the ground field even when
    a and b belong to its quadratic extension. -/
theorem changeWord (hp : Admissible P Q) (sum : (P:F)=a+b) (mul : (Q:F)=a*b)
    (na : a≠0) (nb : b≠0) (pw : 0<w)
    (pos : ∀ j ∈ s, 1<j) (free : ∀ i, 0 < i → i ≤ w*LucasCube.rad s → a^i≠b^i)
    (r t : ℕ) :
    (face P Q (r+4*t) w s:F) =
      ((Q:F)^(t*totalStride w s))^2 * torusWord a b r ((a/b)^(2*t)) w s := by
  induction s generalizing w with
  | nil =>
    rw [face,totalStride]
    exact changeLeaf hp sum mul na nb (free _ pw (by simp [LucasCube.rad])) pw r t
  | cons j s ih =>
    have hj := pos j (by simp)
    have ps := fun i (hi : i ∈ s) => pos i (by simp [hi])
    rw [LucasCube.rad,← mul_assoc] at free
    have le : w*LucasCube.rad s ≤ w*j*LucasCube.rad s :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
    rw [face,Int.cast_mul,ih pw ps (fun i pi e => free i pi (e.trans le)),
      ih (Nat.mul_pos pw (by omega)) ps free,totalStride,torusWord,mul_add,pow_add,mul_pow]
    ring

#print axioms changeWord
end Granville
