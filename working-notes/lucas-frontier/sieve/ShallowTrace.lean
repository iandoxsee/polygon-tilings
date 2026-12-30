import Mathlib.Tactic.Ring

/-! Eliminating the binary choices in the shallow case of shallow.md.
Ian Doxsee used Astra 6.3 extensively. The residue algebra need not be a field. -/
namespace FirstPrimes.ShallowTrace
variable {B A : Type*} [CommRing B] [AddCommGroup A]
variable (tr : B →+ A) (frob : ∀ x, tr (x^2) = tr x)

include frob in
theorem transfer (g i : B) :
    tr ((g^2 + g) * i^2) = tr (g * (i^2+i)) := by
  rw [add_mul, mul_add, map_add, map_add, ← mul_pow, frob, add_comm]

/- Here w is the inverse of 1+b, S = b²+b. No uniqueness of b, i, j
or connectedness of the algebra is required. -/
include frob in
theorem eliminate (R T S b w i j g h Y l Dr Dt : B)
    (hw : (1+b)*w = 1) (hb : b^2+b = S)
    (hi : i^2+i = R*w^2) (hj : j^2+j = T*w^2)
    (hg : g^2+g = l*Dr) (hh : h^2+h = l*Dt)
    (hy : Y^2+S*Y = (l+g)*R+(l+h)*T) :
    tr (l*((R+T)*w^2 + i^2*Dr + j^2*Dt)) = tr Y := by
  have aux : S*w^2 + w = 1 := by
    rw [← hb]
    calc
      _ = b*w*((1+b)*w) + w := by ring
      _ = b*w*1 + w := by rw [hw]
      _ = (1+b)*w := by ring
      _ = 1 := hw
  calc
    _ = tr (l*((R+T)*w^2) + (g^2+g)*i^2 + (h^2+h)*j^2) := by
      rw [hg, hh]; congr 1; ring
    _ = tr (l*((R+T)*w^2) + g*(R*w^2) + h*(T*w^2)) := by
      simp only [map_add, transfer tr frob, hi, hj]
    _ = tr ((Y^2+S*Y)*w^2) := by rw [hy]; congr 1; ring
    _ = tr ((Y*w)^2 + Y*(S*w^2)) := by congr 1; ring
    _ = tr (Y*(S*w^2+w)) := by rw [map_add, frob, mul_add, map_add, add_comm]
    _ = tr Y := by rw [aux, mul_one]

#print axioms transfer
#print axioms eliminate
end FirstPrimes.ShallowTrace
