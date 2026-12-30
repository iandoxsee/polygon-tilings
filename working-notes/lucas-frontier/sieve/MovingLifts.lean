import Mathlib.Tactic.Ring
namespace FirstPrimes.MovingLifts

/-- The starting slopes L,u in the current basis v,s. -/
structure History (L u v s : ℤ) where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  top : L = A*v + B*s
  next : u = C*v + D*s
  pos : -A < B ∧ B < A
  unimod : A*D-B*C = 1 ∨ A*D-B*C = -1

def start (L u : ℤ) : History L u L u :=
  ⟨1,0,0,1,by ring, by ring, by omega, by decide⟩

def advance {L u v s : ℤ} (h : History L u v s) (k z w : ℤ)
    (hk : 2 ≤ k) (hz : z = 1 ∨ z = -1) (eq : v = k*s + z*w) :
    History L u s w where
  A := k*h.A + h.B
  B := z*h.A
  C := k*h.C + h.D
  D := z*h.C
  top := by simp only [h.top,eq];ring
  next := by simp only [h.next,eq];ring
  pos := by
    have := h.pos
    have h' := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ h.A by omega)
    rcases hz with rfl|rfl <;> simp <;> omega
  unimod := by
    rw [show (k*h.A+h.B)*(z*h.C)-z*h.A*(k*h.C+h.D) =
      -z*(h.A*h.D-h.B*h.C) by ring]
    rcases hz with rfl|rfl <;> rcases h.unimod with e|e <;> rw [e] <;> decide

theorem bounds {L u v s : ℤ} (h : History L u v s) (hvs : s < v)
    (g H : ℤ) (hg : 0 < g) (hs : g ≤ s) (e : L = g*H) :
    0 < h.A ∧ h.A ≤ g*H ∧ 0 < h.A+h.B ∧ h.A+h.B ≤ H := by
  have := h.pos
  have ha : 0 < h.A := by omega
  have hb : 0 < h.A+h.B := by omega
  have a := Int.mul_le_mul_of_nonneg_left (show 1 ≤ v-s by omega) ha.le
  have b := Int.mul_le_mul_of_nonneg_right hs hb.le
  have c := Int.mul_pos hg hb
  have l : g*H = h.A*(v-s)+s*(h.A+h.B) := by simp only [←e,h.top];ring
  simp only [Int.mul_one] at a
  have hh : h.A+h.B ≤ H := Int.le_of_mul_le_mul_left (by omega) hg
  omega

theorem recover {L u v s : ℤ} (h : History L u v s) :
    h.A*u - h.C*L = s ∨ h.A*u - h.C*L = -s := by
  simp only [h.top,h.next]
  rw [show h.A*(h.C*v+h.D*s)-h.C*(h.A*v+h.B*s) =
    (h.A*h.D-h.B*h.C)*s by ring]
  rcases h.unimod with e|e <;> rw [e] <;> simp

#print axioms advance
#print axioms bounds
#print axioms recover
end FirstPrimes.MovingLifts
