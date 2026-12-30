import FinishFold

namespace FirstPrimes.RoughLift

/-- Exclude boundaries for the whole short list, simultaneously. -/
def Clear (d M Y a b : ℕ) : Prop :=
  ∀ y, 0<y → y≤Y → ∀ k r, ¬ Tie d M y a b k r

theorem clearConstant {d M Y a b : ℕ} (dp : 0<d) (div : 2*d ∣ b) : Clear d M Y a b := by
  intro y _ _ k r tie
  obtain ⟨n,h⟩ := tie.oddMultiple dp (Nat.modEq_zero_iff_dvd.mpr div)
  have hp : 0<d*(2*n+1) := by positivity
  omega

/-- In folding the numerator, only its residue up to sign matters. -/
theorem clearFold {d M Y a b c k : ℕ} (dp : 0<d) (ok : Clear d M Y a b)
    (e : a=k*b+c ∨ k*b=a+c) : Clear d M Y c b := by
  intro y yp yu z r tie
  rcases e with e|e
  · have div : b ∣ z*M+a*y := by
      rw [e,show z*M+(k*b+c)*y = z*M+c*y+b*(k*y) by ring]
      exact Nat.dvd_add tie.repr (dvd_mul_right _ _)
    exact ok y yp yu z r {tie with repr := div}
  · let j := 2*d-1
    have jp : j+1=2*d := by unfold j;omega
    have jc : d.Coprime j := by
      have h : d.gcd j ∣ 1 := by
        have div : d.gcd j ∣ j+1 := by rw [jp]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left d j) 2
        exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_right d j)).mpr div
      exact Nat.eq_one_of_dvd_one h
    apply ok y yp yu (j*z) (j*r)
    refine ⟨?_,?_,jc.mul_right tie.reduced,?_⟩
    · have h : b ∣ (j*z*M+a*y)+(z*M+c*y) := by
        rw [show (j*z*M+a*y)+(z*M+c*y) = 2*(d*z)*M+(a+c)*y by
          rw [show 2*(d*z)*M=(j+1)*z*M by rw [jp];ring];ring, tie.eq, ←e]
        exact ⟨2*r*M+k*y,by ring⟩
      exact (Nat.dvd_add_iff_left tie.repr).mpr h
    · rw [Nat.mul_mod,tie.odd,show j%2=1 by omega]
    · rw [show d*(j*z)=j*(d*z) by ring,tie.eq]; ring

/-- A comparison law is required only on the realized walk, including its
last fold, and only when the rational boundaries are avoided. -/
structure LocalRules {α : Type} (F : ℕ → ℕ → α) (d M Y L u t x : ℕ) : Prop where
  swap : ∀ v s a b, Walk L u t x v s a b →
    Clear d M Y a b → Clear d M Y b a → F b a=F a b
  last : ∀ v s a b k c, Walk L u t x v s a b → v=2*k*s → 0<c → 2*d ∣ c →
    (a=2*k*b+c ∨ 2*k*b=a+c) → Clear d M Y c b → Clear d M Y b c → F c b=F b c

/-- Ordinary numerator periodicity and reflection, valid for strict
counts even when the numerator has a common factor with the modulus. -/
structure FoldRule {α : Type} (F : ℕ → ℕ → α) : Prop where
  fold : ∀ a b c k, (a=2*k*b+c ∨ 2*k*b=a+c) → F a b=F c b
  periodic : ∀ a b a', a' ≡ a [MOD 2*b] → F a' b=F a b

def Safe (d M Y L u t x : ℕ) : Prop :=
  ∀ v s a b, Walk L u t x v s a b → Clear d M Y a b ∧ Clear d M Y b a

theorem endpointEval {α : Type} {F : ℕ → ℕ → α} {d M Y L u t x v s a b k c : ℕ}
    (dp : 0<d) (rule : FoldRule F) (laws : LocalRules F d M Y L u t x)
    (safe : Safe d M Y L u t x)
    (path : Walk L u t x v s a b) (ve : v=2*k*s) (cp : 0<c) (cm : 2*d ∣ c)
    (terminal : a=2*k*b+c ∨ 2*k*b=a+c) : F x (L*t) = F b c := by
  have eq : ∀ i j A B, Walk L u t x i j A B → F x (L*t)=F B A := by
    intro i j A B walk
    induction walk with
    | start => rfl
    | @step v s z a b c k prev _ _ _ e ih =>
      obtain ⟨ac,bc⟩ := safe _ _ _ _ prev
      exact ih.trans ((laws.swap _ _ _ _ prev ac bc).trans
        (rule.fold _ _ _ k (e.imp And.right And.right)))
  obtain ⟨ac,bc⟩ := safe _ _ _ _ path
  exact (eq _ _ _ _ path).trans ((laws.swap _ _ _ _ path ac bc).trans
    ((rule.fold _ _ _ k terminal).trans (laws.last _ _ _ _ k c path ve cp cm terminal
      (clearFold dp ac terminal) (clearConstant dp cm))))


/-- Finite progression theorem for the final, non-dyadic lift. -/
theorem periodicLift {α : Type} (F : ℕ → ℕ → α) (rule : FoldRule F)
    (g f C T R d t u x M Y h : ℕ)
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
    (law : LocalRules F d M Y (2*g*R) u t x)
    (law' : LocalRules F d M Y (2*g*R) u (t+h) (x+u*h)) :
    F x (2*g*R*t) = F (x+u*h) (2*g*R*(t+h)) := by
  have gp : 0<g := by obtain ⟨i,e⟩ := hg; rw [e]; positivity
  have dp : 0<d := by rw [df]; positivity
  have par : (2*g*R)%2 ≠ u%2 := by rw [mul_assoc];omega
  have main (t' x' : ℕ) (bt : t' ≡ 1 [MOD 2*d])
      (pt : R ∣ t' ∨ t' ≡ T*d [MOD R] ∨ R ∣ t'+T*d)
      (it : x'=u*t'+2*d*g ∨ x'+2*d*g=u*t') (le : t≤t') :
      Safe d M Y (2*g*R) u t' x' := by
    intro v s a b path
    have ok (y : ℕ) (yp : 0<y) (yu : y≤Y) :=
      noFoldTie g f C T R d t' u x' v s a b M y hg fo fb df ch pr rm large dr bt pt
        odd lt it path yp (yu.trans_lt yr) (by
          have hh := Nat.mul_le_mul_left (2*g*(2*d*g)*d) yu
          dsimp only at size ⊢
          omega)
    exact ⟨fun y p l k r => (ok y p l k r).1, fun y p l k r => (ok y p l k r).2⟩
  have dh : 2*d ∣ h := dvd_trans (show 2*d ∣ 2*(2*g*R*(2*d*g)) from
    ⟨2*(2*g*R)*g,by ring⟩) period
  have rh : R ∣ h := dvd_trans (show R ∣ 2*(2*g*R*(2*d*g)) from
    ⟨2*(2*g)*(2*d*g),by ring⟩) period
  have bt : t+h ≡ 1 [MOD 2*d] := by simpa using base.add (Nat.modEq_zero_iff_dvd.mpr dh)
  have pt : R ∣ t+h ∨ t+h ≡ T*d [MOD R] ∨ R ∣ t+h+T*d := by
    rcases pick with p|p|p
    · exact .inl (Nat.dvd_add p rh)
    · exact .inr (.inl (by simpa using p.add (Nat.modEq_zero_iff_dvd.mpr rh)))
    · rw [Nat.add_right_comm t h]; exact .inr (.inr (Nat.dvd_add p rh))
  have it : x+u*h=u*(t+h)+2*d*g ∨ x+u*h+2*d*g=u*(t+h) := by
    rw [mul_add]; omega
  obtain ⟨v,s,a,b,k,c,path,path',ve,cp,cm,rel,rel',cong⟩ :=
    repeatEndpoint (by omega) (by omega) lt par init base (dvd_mul_right _ _)
      (by positivity) big period
  have e := endpointEval dp rule law (main t x base pick init le_rfl) path ve cp cm rel
  have e' := endpointEval dp rule law' (main _ _ bt pt it (by omega)) path' ve cp cm rel'
  exact e.trans ((rule.periodic _ _ _ cong).symm.trans e'.symm)

#print axioms clearFold
#print axioms endpointEval
#print axioms periodicLift
end FirstPrimes.RoughLift
