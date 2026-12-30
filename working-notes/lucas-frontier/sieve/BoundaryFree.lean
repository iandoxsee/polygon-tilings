import AffineFold

namespace FirstPrimes.RoughLift

/-- k is a nonnegative representative. Both reflected boundaries are
included by taking r or 2d-r as the reduced numerator. -/
structure Tie (d M y a b k r : ℕ) : Prop where
  repr : b ∣ k*M + a*y
  odd : k%2 = 1
  reduced : d.Coprime r
  eq : d*k = b*r

theorem Tie.oddMultiple {d M y a b k r s : ℕ} (tie : Tie d M y a b k r)
    (dp : 0<d) (aff : b ≡ s [MOD 2*d]) :
    ∃ n : ℕ, s=d*(2*n+1) := by
  have div : d ∣ b := tie.reduced.dvd_of_dvd_mul_right ⟨k,tie.eq.symm⟩
  obtain ⟨h,hb⟩ := div
  obtain ⟨l,hl⟩ := (aff.dvd_iff (dvd_mul_left _ _)).mp (show d ∣ b from ⟨h,hb⟩)
  rw [hb,hl,Nat.mul_comm 2 d] at aff
  have hh : h ≡ l [MOD 2] := Nat.ModEq.mul_left_cancel' (by omega) aff
  have e : k=h*r := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [tie.eq,hb,mul_assoc]
  have par := tie.odd
  rw [e,Nat.mul_mod] at par
  have oh : h%2=1 := by
    by_contra bad
    rw [show h%2=0 by omega] at par
    simp at par
  change h%2=l%2 at hh
  exact ⟨l/2,by rw [hl,show 2*(l/2)+1=l by omega]⟩

theorem Tie.obstruction {d M y a b k r v s D : ℕ} (tie : Tie d M y a b k r)
    (det : Det v s a b D) : b ∣ D*d*y := by
  have h : b ∣ d*(k*M+a*y) := dvd_mul_of_dvd_right tie.repr d
  rw [Nat.mul_add,←Nat.mul_assoc,tie.eq] at h
  have h' := (Nat.dvd_add_iff_right (show b ∣ b*r*M from ⟨r*M,by ring⟩)).mpr h
  have hs : b ∣ s*a*d*y := by
    rw [show s*a*d*y=s*(d*(a*y)) by ring]
    exact dvd_mul_of_dvd_right h' s
  have hv : b ∣ v*b*d*y := ⟨v*d*y,by ring⟩
  rcases det with e|e
  · rw [e,Nat.add_mul,Nat.add_mul] at hv
    exact (Nat.dvd_add_iff_right hs).mpr hv
  · rw [e,Nat.add_mul,Nat.add_mul] at hs
    exact (Nat.dvd_add_iff_right hv).mpr hs

theorem Tie.smallShared {d M y a b k r v s D R t : ℕ} (tie : Tie d M y a b k r)
    (prime : R.Prime) (yd : 0<y) (yr : y<R) (dp : 0<d) (dr : d<R)
    (pos : 0<D) (sp : 0<s)
    (det : Det v s a b (R*D)) (low : s*t ≤ b+R*D)
    (scale : R*D+2*(D*d*y)<t) : R ∣ a ∧ R ∣ b ∧ 2*s<R := by
  have obs := tie.obstruction det
  rw [show R*D*d*y=R*(D*d*y) by ring] at obs
  have pr := prime.pos
  have pp : 0<D*d*y := by positivity
  have sm : 2*s<R := by
    by_contra h
    have ub := Nat.le_of_dvd (Nat.mul_pos pr pp) obs
    have x := Nat.mul_lt_mul_of_pos_left scale sp
    have y₁ := Nat.mul_le_mul_right (R*D) sp
    have y₂ := Nat.mul_le_mul_right (D*d*y) (show R ≤ 2*s by omega)
    linarith only [x,y₁,y₂,low,ub]
  have rb : R ∣ b := by
    by_contra h
    have db := (prime.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left obs
    have := Nat.le_of_dvd pp db
    have hst : t ≤ s*t := by simpa using Nat.mul_le_mul_right t sp
    omega
  have rk : R ∣ k := by
    have h : R ∣ d*k := by rw [tie.eq]; exact dvd_mul_of_dvd_left rb r
    exact (prime.dvd_mul.mp h).resolve_left (fun x => dr.not_ge (Nat.le_of_dvd dp x))
  have ray := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left rk M)).mpr (rb.trans tie.repr)
  exact ⟨(prime.dvd_mul.mp ray).resolve_right
    (fun x => yr.not_ge (Nat.le_of_dvd yd x)),rb,sm⟩


/-- At any stage with positive slopes, neither orientation is on a
rational boundary. There is no assumption about the gcd of the entries. -/
theorem noFoldTie (g f C T R d t u x v s a b M y : ℕ)
    (hg : ∃ i : ℕ, g=2^i) (fo : f%2=1) (fb : 3<f) (df : d=g*f)
    (ch : Choice g f C T) (pr : R.Prime) (rm : R%(2*C)=1)
    (large : 4*(2*g)*C<R) (dr : T*d<R)
    (base : t ≡ 1 [MOD 2*d]) (pick : R ∣ t ∨ t ≡ T*d [MOD R] ∨ R ∣ t+T*d)
    (odd : u%2=1) (lt : u<2*g*R)
    (init : x=u*t+2*d*g ∨ x+2*d*g=u*t)
    (path : Walk (2*g*R) u t x v s a b)
    (yp : 0<y) (yr : y<R)
    (size : let D := 2*g*(2*d*g)
            R*D+2*(D*d*y)<t) :
    ∀ k r, ¬ Tie d M y a b k r ∧ ¬ Tie d M y b a k r := by
  let L := 2*g*R
  let D := 2*g*(2*d*g)
  have gp : 0<g := by obtain ⟨i,e⟩ := hg; rw [e]; positivity
  have dp : 0<d := by rw [df]; positivity
  have cp := ch.big
  have tp : 0<T := by rcases ch.kind with h|h <;> omega
  have cR : C<R := by
    have h := Nat.mul_le_mul_right C (show 1 ≤ 4*(2*g) by omega)
    omega
  have dR : d<R := by
    have h := Nat.mul_le_mul_right d tp
    omega
  have rpos := pr.pos
  have dp' : 0<D := by unfold D; positivity
  have eq : 2*g*R*(2*d*g)=R*D := by unfold D; ring
  have data := path.data (by omega) (by omega) lt init base (dvd_mul_right _ _)
  rw [eq] at data
  obtain ⟨reach,prev,sp,sv,det,av,bs,am,bm,back⟩ := data
  have prohibit (i j A B k r : ℕ) (pos : 0<j)
      (step : j=L ∨ ∃ w, TailReach L u w j)
      (ds : Det i j A B (R*D)) (bj : j*t ≤ B+R*D) (modB : B ≡ j [MOD 2*d])
      (rev : R ∣ A → R ∣ B → R ∣ x) (tie : Tie d M y A B k r) : False := by
    obtain ⟨ra,rb,small⟩ := tie.smallShared pr yp yr dp dR dp' pos ds bj size
    rcases step with hj|⟨w,hw⟩
    · have h := Nat.mul_le_mul_right R (show 1≤2*g by omega)
      unfold L at hj
      omega
    have res := exceptionalResidue g f C T R d t u x ch pr (Nat.mul_pos tp dp) dr cR
      pick init (rev ra rb)
    obtain ⟨j₀,jo,jl,shape⟩ := exceptionalShape g R C u ch.even cR odd lt res
    have multiple := tie.oddMultiple dp modB
    rw [df] at multiple
    exact small.not_ge (oddSlopeLarge g C R f j₀ u w j hg ch.pow ch.even fb fo
      ch.avoid jo jl rm large shape hw multiple)
  intro k r
  exact ⟨prohibit v s a b k r sp (.inr ⟨v,reach⟩) det bs bm (back R),
    prohibit s v b a k r (by omega) prev (Or.symm det) av am (fun rb ra => back R ra rb)⟩

#print axioms Tie.oddMultiple
#print axioms Tie.obstruction
#print axioms Tie.smallShared
#print axioms noFoldTie
end FirstPrimes.RoughLift
