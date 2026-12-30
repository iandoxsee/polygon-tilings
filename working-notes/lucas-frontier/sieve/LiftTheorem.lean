import MixedCompare
namespace FirstPrimes.RoughLift

/-- Every comparison in the fold, including at its terminal pair,
is inside the stated box and has opposite parity. -/
theorem rangeToLocal {M Z Y d r B L u t x E : ℕ}
    (law : RangeInput M Z Y d r B)
    (dp : 0<d) (cop : d.Coprime r) (rd : r<d)
    (hp : 0<u) (lt : u<L) (par : L%2 ≠ u%2)
    (init : x=u*t+E ∨ x+E=u*t) (hm : t ≡ 1 [MOD 2*d]) (em : 2*d ∣ E)
    (size : L*E<t) (room : L*t+L*E ≤ B) :
    LocalRules (strictCount M d r Y) d M Y L u t x := by
  have lp : 1≤L := by omega
  have box (v s a b : ℕ) (path : Walk L u t x v s a b) :
      0<a ∧ 0<b ∧ a≤B ∧ b≤B ∧ a%2 ≠ b%2 ∧ Det v s a b (L*E) := by
    obtain ⟨_,_,sp,sv,det,lo₁,lo₂,ha,hb,_⟩ := path.data lp hp lt init hm em
    obtain ⟨vl,up₁,up₂⟩ := path.upper lp hp lt init
    have x₁ := Nat.mul_le_mul_right t vl
    have x₂ := Nat.mul_le_mul_right t sv.le
    have x₃ : t≤s*t := by simpa using Nat.mul_le_mul_right t sp
    have pa : a%2 = v%2 := ha.of_dvd (dvd_mul_right 2 d)
    have pb : b%2 = s%2 := hb.of_dvd (dvd_mul_right 2 d)
    have vp := path.parity par
    exact ⟨by omega,by omega,by omega,by omega,by omega,det⟩
  constructor
  · intro v s a b path ac bc
    obtain ⟨ap,bp,au,bu,opp,_⟩ := box _ _ _ _ path
    exact law.swap dp cop rd bp ap bu au opp.symm bc ac
  · intro v s a b k c path ve cp _ sign cc bc
    obtain ⟨_,bp,_,bu,opp,det⟩ := box _ _ _ _ path
    have sp := (path.data lp hp lt init hm em).2.2.1
    have cu : c≤B := by
      have cl : c ≤ s*c := by simpa using Nat.mul_le_mul_right c sp
      rw [ve] at det
      have he : 2*k*s*b=s*(2*k*b) := by ring
      rcases sign with e|e
      · rcases det with h|h <;> rw [he,e] at h <;> linarith only [Nat.zero_le (L*t), Nat.zero_le (L*E), h, cl, room]
      · rcases det with h|h <;> rw [he,e] at h <;> linarith only [Nat.zero_le (L*t), Nat.zero_le (L*E), h, cl, room]
    have par' : c%2 ≠ b%2 := by
      rcases sign with e|e <;> rw [mul_assoc] at e <;> omega
    exact law.swap dp cop rd cp bp cu bu par' cc bc

/-- Periodicity of a strict mixed count on the final lifted level.
The sole comparison input concerns the original (non-rounded) counts
on a finite box and the error budget at its outer corner. -/
theorem strictLiftPeriod (M Z Y d r B g f C T R t u x h : ℕ)
    (law : RangeInput M Z Y d r B) (cop : d.Coprime r) (rd : r<d)
    (hg : ∃ i : ℕ, g=2^i) (fo : f%2=1) (fb : 3<f) (df : d=g*f)
    (ch : Choice g f C T) (pr : R.Prime) (rm : R%(2*C)=1)
    (large : 4*(2*g)*C<R) (dr : T*d<R)
    (base : t ≡ 1 [MOD 2*d]) (pick : R ∣ t ∨ t ≡ T*d [MOD R] ∨ R ∣ t+T*d)
    (odd : u%2=1) (lt : u<2*g*R)
    (init : x=u*t+2*d*g ∨ x+2*d*g=u*t)
    (yr : Y<R)
    (size : let D := 2*g*(2*d*g)
            R*D+2*(D*d*Y)<t)
    (big : 2*(2*g*R*(2*d*g))<t)
    (period : 2*(2*g*R*(2*d*g)) ∣ h)
    (room : 2*g*R*(t+h)+2*g*R*(2*d*g) ≤ B) :
    strictCount M d r Y x (2*g*R*t) =
    strictCount M d r Y (x+u*h) (2*g*R*(t+h)) := by
  have dp : 0<d := by omega
  have par : (2*g*R)%2 ≠ u%2 := by rw [mul_assoc];omega
  have dh : 2*d ∣ h := dvd_trans (show 2*d ∣ 2*(2*g*R*(2*d*g)) from
    ⟨2*(2*g*R)*g,by ring⟩) period
  have bt : t+h ≡ 1 [MOD 2*d] := by simpa using base.add (Nat.modEq_zero_iff_dvd.mpr dh)
  have it : x+u*h=u*(t+h)+2*d*g ∨ x+u*h+2*d*g=u*(t+h) := by rw [mul_add];omega
  have box := Nat.mul_le_mul_left (2*g*R) (Nat.le_add_right t h)
  exact periodicLift _ (strictFoldRule M d r Y) g f C T R d t u x M Y h
    hg fo fb df ch pr rm large dr base pick odd lt init yr size big period
    (rangeToLocal law dp cop rd (by omega) lt par init base (dvd_mul_right _ _) (by omega) (by omega))
    (rangeToLocal law dp cop rd (by omega) lt par it bt (dvd_mul_right _ _) (by omega) room)

#print axioms rangeToLocal
#print axioms strictLiftPeriod
end FirstPrimes.RoughLift
