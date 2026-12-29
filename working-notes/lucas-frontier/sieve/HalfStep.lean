import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace HalfStep

/- The paired floor identity, followed by the integer parity obstruction.
The derivation of the sign equations is in half-step.md. -/

theorem paired (p t j d : ℕ) (hp : 0 < p) (hj : j%2=1) :
    (2*t*j+d)/(2*p) + ((2*t+p)*j+d)/(2*p) =
    (2*t*j+d)/p + j/2 := by
  rw [Nat.mul_comm 2 p, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      show (2*t+p)*j+d = p*j+(2*t*j+d) by ring, Nat.mul_add_div hp]
  omega

theorem evenFloor (p t j d : ℕ) :
    (2*t*j+d)/(2*p) = (t*j+d/2)/p := by
  rw [← Nat.div_div_eq_div_mul, mul_assoc, Nat.mul_add_div (by decide : 0<2)]

-- O b x counts odd positive integers at most both 2*b and x.

def O (b x : ℕ) := min b ((x+1)/2)

def four (p b u z : ℕ) : Prop :=
  O b u % 2 = z ∧ O b (p-1-u) % 2 = z ∧
  (O b (u/2) + O b ((p+u)/2)) % 2 = z ∧
  (O b ((p-1-u)/2) + O b ((2*p-1-u)/2)) % 2 = z
set_option maxHeartbeats 2000000
lemma uncapped {b x y : ℕ} (h : x≤y) (hne : O b x %2 ≠ O b y %2) :
    (x+1)/2 < b := by
  unfold O at *
  omega

lemma relax (x b : ℕ) : O b x = (x+1)/2 ∨ O b x = b := min_choice _ _ |>.symm

def U (x : ℕ) := (x+1)/2%2
def one (x m z : ℕ) : Prop := x=z ∨ m=z
def pair (x y m z : ℕ) : Prop :=
  (x+y)%2=z ∨ (m+y)%2=z ∨ (x+m)%2=z ∨ (m+m)%2=z

lemma canOne (x b z : ℕ) (h : O b x%2=z) : one (U x) (b%2) z := by
  unfold one U
  rcases relax x b with e|e <;> rw [e] at h <;> simp [h]

lemma canPair (x y b z : ℕ) (h : (O b x+O b y)%2=z) :
    pair (U x) (U y) (b%2) z := by
  unfold pair U
  rcases relax x b with e|e <;> rcases relax y b with f|f <;>
    rw [e,f] at h <;> omega

-- A relaxation using only the uncapped parities and the cap modulo two.
def test (p d m : ℕ) : Prop :=
  let z := U (p-1-d)
  let w := U (d/2)
  z ≠ w ∧ U ((p-1-d)/2) = 1 ∧ one (U d) m z ∧ one (U (p-1-d/2)) m w ∧
    one (U ((p+d)/2)) m 1 ∧
    pair (U (d/2/2)) (U ((p+d/2)/2)) m w ∧
    pair (U ((p-1-d/2)/2)) (U ((2*p-1-d/2)/2)) m w

instance (p d m : ℕ) : Decidable (test p d m) := by unfold test one pair; infer_instance

theorem table : ∀ x : Fin 4, ∀ y : Fin 16, ∀ m : Fin 2,
    ¬ test (17+2*x.val) y.val m.val := by decide +kernel

lemma congrU {x y : ℕ} (h : x%4=y%4) : U x = U y := by
  unfold U
  omega

-- p modulo 8 and d modulo 16 suffice.
lemma same {p d P D : ℕ} (hd : d<p) (hD : D<P) (hp : p%8=P%8) (h : d%16=D%16)
    (m : ℕ) : test p d m ↔ test P D m := by
  unfold test
  dsimp only
  rw [congrU (x:=p-1-d) (y:=P-1-D) (by omega), congrU (x:=d/2) (y:=D/2) (by omega),
    congrU (x:=(p-1-d)/2) (y:=(P-1-D)/2) (by omega), congrU (x:=d) (y:=D) (by omega),
    congrU (x:=p-1-d/2) (y:=P-1-D/2) (by omega),
    congrU (x:=(p+d)/2) (y:=(P+D)/2) (by omega),
    congrU (x:=d/2/2) (y:=D/2/2) (by omega),
    congrU (x:=(p+d/2)/2) (y:=(P+D/2)/2) (by omega),
    congrU (x:=(p-1-d/2)/2) (y:=(P-1-D/2)/2) (by omega),
    congrU (x:=(2*p-1-d/2)/2) (y:=(2*P-1-D/2)/2) (by omega)]
-- The four integer tests cannot have two different common parities.
theorem incompatible (p b d z w : ℕ) (hp : p%2=1) (hd : d<p)
    (h : four p b d z) (g : four p b (d/2) w) : z = w := by
  by_contra ne
  obtain ⟨a0,a1,a2,a3⟩ := h
  obtain ⟨a4,a5,a6,a7⟩ := g
  have low1 := uncapped (b:=b) (x:=p-1-d) (y:=p-1-d/2) (by omega) (by omega)
  have low2 := uncapped (b:=b) (x:=d/2) (y:=d) (by omega) (by omega)
  rw [O, min_eq_right low1.le] at a1
  rw [O, min_eq_right low2.le] at a4
  rw [show O b (d/2) = (d/2+1)/2 from min_eq_right low2.le] at a2
  have low4 : O b ((p-1-d)/2) = ((p-1-d)/2+1)/2 := min_eq_right (by omega)
  rw [low4] at a3
  have eq : (2*p-1-d)/2 = p-1-d/2 := by omega
  rw [eq] at a3
  have c : O b ((p+d)/2) %2 = 1 := by omega
  have h4 : U ((p-1-d)/2) = 1 := by unfold U; omega
  have result : test p d (b%2) := by
    unfold test
    dsimp only
    rw [show U (p-1-d) = z from a1, show U (d/2) = w from a4]
    exact ⟨ne,h4,canOne _ _ _ a0,canOne _ _ _ a5,canOne _ _ _ c,
      canPair _ _ _ _ a6,canPair _ _ _ _ a7⟩
  exact table ⟨p%8/2,by omega⟩ ⟨d%16,by omega⟩ ⟨b%2,by omega⟩
    ((same hd (P:=17+2*(p%8/2)) (D:=d%16) (by omega) (by omega) (by omega) _).mp result)
#print axioms paired
#print axioms evenFloor
#print axioms table
#print axioms incompatible
end HalfStep
