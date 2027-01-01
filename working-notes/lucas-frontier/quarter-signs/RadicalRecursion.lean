import SharedHalves

namespace Granville.RadicalRecursion

/-- The ordinate of the next point has the positive product sign. -/
theorem ordinate {R : Type*} [CommRing R] (a b c d : R) :
    let s := a+b+c+d
    let p := a*b+a*c+a*d+b*c+b*d+c*d
    let q := a*b*c+a*b*d+a*c*d+b*c*d
    s*p*q - s^2*(a*b*c*d) - q^2 =
      (a+b)*(a+c)*(a+d)*(b+c)*(b+d)*(c+d) := by
  dsimp only
  ring

/-- The opposite triangle and the new abscissa multiply to
    the same six-edge product at every vertex. -/
theorem abscissa {R : Type*} [CommRing R] (a b c d : R) :
    let s := a+b+c+d
    let q := a*b*c+a*b*d+a*c*d+b*c*d
    (s*a^2+q)*(b+c)*(b+d)*(c+d) =
      (a+b)*(a+c)*(a+d)*(b+c)*(b+d)*(c+d) := by
  dsimp only
  ring

/-- Two deck-sign differences isolate a quartet from any period
    supported on the quartets containing a specified pair. -/
theorem isolate {X A : Type*} [DecidableEq X] [AddCommGroup A]
    (L : AddSubgroup (X → A)) (p q : X → Bool)
    (flip : ∀ r, r = p ∨ r = q → ∀ v ∈ L,
      (fun x => if r x then -v x else v x) ∈ L)
    (v : X → A) (hv : v ∈ L) (x : X)
    (hp : p x = true) (hq : q x = true)
    (support : ∀ y, p y = true → q y = true → y ≠ x → v y = 0) :
    (fun y => if y = x then (4 : ℕ) • v x else 0) ∈ L := by
  have h := L.sub_mem hv (flip p (Or.inl rfl) v hv)
  have g := L.sub_mem h (flip q (Or.inr rfl) _ h)
  refine Eq.mpr (congrArg (fun z => z ∈ L) ?_) g
  funext y
  by_cases e : y = x
  · subst y
    simp [hp,hq]
    abel
  · cases py : p y <;> cases qy : q y <;> simp [e,py,qy]
    all_goals first | exact support y py qy e | simp [support y py qy e]

/-- The next parameter t' = t*s/(s+q) loses exactly one
    dyadic digit when the four marked roots are 1 mod 8. -/
theorem precision {R : Type*} [CommRing R] (a b c d : R) :
    let x := 1+8*a
    let y := 1+8*b
    let z := 1+8*c
    let w := 1+8*d
    let s := x+y+z+w
    let q := x*y*z+x*y*w+x*z*w+y*z*w
    s = 4*(1+2*(a+b+c+d)) ∧
    s+q = 8*(1+4*(a+b+c+d)+16*(a*b+a*c+a*d+b*c+b*d+c*d)+
      64*(a*b*c+a*b*d+a*c*d+b*c*d)) := by
  dsimp only
  constructor <;> ring

/-- Triangle sign differences reduce to the four cross edges. -/
theorem faces {R : Type*} [CommRing R] [CharP R 2]
    (ij ik il jk jl kl : R) :
    (ik+il+kl)+(jk+jl+kl) = ik+il+jk+jl ∧
    (ij+ik+jk)+(ij+il+jl)+(ik+il+kl)+(jk+jl+kl) = 0 := by
  have two : (2:R) = 0 := CharP.cast_eq_zero R 2
  constructor
  · linear_combination kl * two
  · linear_combination (ij+ik+il+jk+jl+kl) * two

#print axioms faces
#print axioms precision
#print axioms ordinate
#print axioms abscissa
#print axioms isolate
end Granville.RadicalRecursion
