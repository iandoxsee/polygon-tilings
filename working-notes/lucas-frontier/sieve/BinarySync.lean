import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Binary compatibility in a product of residue fields. The two Artin–Schreier
right sides are determined by the chosen solutions, so the obstruction only
needs two inputs. These statements include split primes and arbitrarily many
local components. No bit enumeration is needed.
-/
namespace FirstPrimes.BinarySync
variable {B W : Type*} [CommRing B] [AddCommGroup W]

/-- In characteristic two this is x²+x. The subtraction is convenient
when reducing x(1−x) from characteristic zero. -/
def AS (x : B) := x - x^2
def Constant (x : B) : Prop := x = 0 ∨ x = 1

variable (h₂ : (2:B) = 0) {i j I J e b x y r t S : B} {O : B × B →+ W}

theorem AS_mul (he : AS e = 0) (i : B) : AS (i*e) = AS i * e := by
  have hs : e^2 = e := (sub_eq_zero.mp he).symm
  unfold AS
  rw [mul_pow, hs, sub_mul]

include h₂ in
theorem AS_sub (x y : B) : AS (x-y) = AS x - AS y := by
  unfold AS
  linear_combination (x*y-y^2)*h₂

include h₂ in
theorem AS_add (x y : B) : AS (x+y) = AS x + AS y := by
  unfold AS
  linear_combination -(x*y)*h₂

/-- The digit pair in the halving calculation, before quotienting by units. -/
def pair (dr dt ds : B) (v : B × B) : B × B :=
  (AS v.1 + AS v.2 + v.1^2*dr + v.2^2*dt,
    AS v.2 + v.1^2*(1+dr) + (v.1+v.2)^2*(1+ds))

def digitMap (dr dt ds : B) (hc : (2:B) = 0) : B × B →+ B × B where
  toFun := pair dr dt ds
  map_zero' := by simp [pair, AS]
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    have sq (u v : B) : (u+v)^2 = u^2+v^2 := by linear_combination u*v*hc
    simp only [pair, Prod.fst_add, Prod.snd_add, AS_add hc, add_assoc]
    apply Prod.ext
    · simp only [Prod.fst_add,sq]
      ring
    · simp only [Prod.snd_add,sq]
      ring

/-- One obstruction vanishes for some choices of local square roots. -/
def Possible (O : B × B →+ W) (r t : B) : Prop :=
  ∃ i j, AS i = r ∧ AS j = t ∧ O (i,j) = 0

/-- Binary independence modulo the three constant columns. -/
def Rigid (O : B × B →+ W) (I J : B) : Prop :=
  ∀ e u v : B, AS e = 0 → AS u = 0 → AS v = 0 →
    O (I*e+u, J*e+v) = 0 → Constant e ∧ Constant u ∧ Constant v

/- The sign mask e and the two torsion masks are forced to be constant. -/
include h₂ in
theorem synchronize (hr : Rigid O I J) (he : AS e = 0)
    (hi : AS i = AS I * e) (hj : AS j = AS J * e) (hz : O (i,j) = 0) :
    Constant e ∧ Constant (i-I*e) ∧ Constant (j-J*e) := by
  refine hr e _ _ he ?_ ?_ ?_
  · rw [AS_sub h₂, AS_mul he, hi, sub_self]
  · rw [AS_sub h₂, AS_mul he, hj, sub_self]
  · simpa only [add_sub_cancel] using hz

theorem torsion_constant (hr : Rigid O I J) (hi : AS i = 0) (hj : AS j = 0)
    (hz : O (i,j) = 0) : Constant i ∧ Constant j := by
  exact (hr 0 i j (by simp [AS]) hi hj (by simpa using hz)).2

/-- No solution of the two additive equations, or one solution outside
the obstruction span. Use I=J=0 to include only torsion columns. -/
def Reject (O : B × B →+ W) (I J r t : B) : Prop :=
  (¬ ∃ i j, AS i = r ∧ AS j = t) ∨
    ∃ i j, AS i = r ∧ AS j = t ∧
      ∀ e u v : B, AS e = 0 → AS u = 0 → AS v = 0 → O (i,j) ≠ O (I*e+u,J*e+v)

/- The certificate for one right side excludes every translate by a
component of the center columns. This includes changes of both roots. -/
include h₂ in
theorem reject_shift (cert : Reject O I J r t) (he : AS e = 0) :
    ¬ Possible O (r-AS I*e) (t-AS J*e) := by
  rintro ⟨i,j,hi,hj,hz⟩
  rcases cert with no | ⟨a,b,ha,hb,hout⟩
  · exact no ⟨i+I*e,j+J*e, by rw [AS_add h₂, hi, AS_mul he, sub_add_cancel],
      by rw [AS_add h₂, hj, AS_mul he, sub_add_cancel]⟩
  · refine hout e (a-i-I*e) (b-j-J*e) he ?_ ?_ ?_
    · rw [AS_sub h₂, AS_sub h₂, ha, hi, AS_mul he]; ring
    · rw [AS_sub h₂, AS_sub h₂, hb, hj, AS_mul he]; ring
    · rw [add_sub_cancel, add_sub_cancel]
      change O (a,b) = O ((a,b)-(i,j))
      rw [map_sub, hz, sub_zero]

include h₂ in
theorem reject_unshifted (cert : Reject O I J r t) : ¬ Possible O r t := by
  simpa only [mul_zero, sub_zero] using reject_shift h₂ cert (e := 0) (by simp [AS])

/-- S is invertible in applications. If b(1−b)=S, then
(1−b)⁻² R₀ = b² (R₀/S²). The latter avoids division in a product ring. -/
def ShallowReject (O : B × B →+ W) (I J S : B) : Prop :=
  (¬ ∃ b, AS b = S) ∨
    ∃ b, AS b = S ∧ Reject O I J (AS I*b^2) (AS J*b^2)

include h₂ in
theorem shallow (cert : ShallowReject O I J S) (hb : AS b = S) :
    ¬ Possible O (AS I*b^2) (AS J*b^2) := by
  rcases cert with no | ⟨a,ha,test⟩
  · exact (no ⟨b,hb⟩).elim
  · have he : AS (a-b) = 0 := by rw [AS_sub h₂, ha, hb, sub_self]
    have heq : a-b = a^2-b^2 := by
      unfold AS at ha hb
      linear_combination ha - hb
    have h := reject_shift h₂ test he
    rw [heq, ← mul_sub, ← mul_sub, sub_sub_cancel] at h
    exact h
end FirstPrimes.BinarySync
