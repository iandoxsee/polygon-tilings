import Normal28

noncomputable section
namespace Granville.RationalTriple
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open LayerPrimitive ExceptionAudit LucasTwist Real LucasContact

def places (x y z a b c : ℕ) : Prop :=
  (a=x ∧ b=y ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨ (a=z ∧ b=y ∧ c=x)

/-- Normalize the three magnitudes and put their largest entry last. -/
def matchesLucas (x y z a b c : ℕ) : Prop :=
  let g := x.gcd y
  places (x/g) (y/g) (z/g) a b c

def fromLucas (P Q : ℤ) (n a b c : ℕ) : Prop :=
  matchesLucas ((V P Q n).natAbs^2) (4*Q.natAbs^n)
    ((P^2-4*Q).natAbs*(U P Q n).natAbs^2) a b c

private theorem orient {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (cp : x.Coprime y) (eq : x+y=z ∨ x+z=y ∨ y+z=x) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧ places x y z a b c ∧ a*b*c=x*y*z ∧ x ≤ c ∧ z ≤ c := by
  rcases eq with h|h|h
  · exact ⟨x,y,z,hx,hy,h,cp,Or.inl ⟨rfl,rfl,rfl⟩,rfl,by omega,by omega⟩
  · rw [← h, Nat.coprime_self_add_right] at cp
    exact ⟨x,z,y,hx,hz,h,cp,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),by ring,by omega,by omega⟩
  · rw [← h, Nat.coprime_self_add_left] at cp
    exact ⟨z,y,x,hz,hy,by omega,cp,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),by ring,by omega,by omega⟩

private theorem identify {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (small : x.gcd y ≤ 4) (eq : x+y=z ∨ x+z=y ∨ y+z=x) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧ matchesLucas x y z a b c ∧ a*b*c ∣ x*y*z ∧ x ≤ 4*c ∧ z ≤ 4*c := by
  let g := x.gcd y
  have pg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dy : g ∣ y := Nat.gcd_dvd_right _ _
  have dz : g ∣ z := by
    rcases eq with e|e|e
    · exact e ▸ dvd_add dx dy
    · rw [← e] at dy
      exact (Nat.dvd_add_right dx).mp dy
    · rw [← e] at dx
      exact (Nat.dvd_add_right dy).mp dx
  have ex := Nat.mul_div_cancel' dx
  have ey := Nat.mul_div_cancel' dy
  have ez := Nat.mul_div_cancel' dz
  have pos (w : ℕ) (pw : 0 < w) (h : g*(w/g)=w) : 0<w/g := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, mul_zero] at h
    omega
  have div : x/g+y/g=z/g ∨ x/g+z/g=y/g ∨ y/g+z/g=x/g := by
    rcases eq with e|e|e
    · left; apply Nat.eq_of_mul_eq_mul_left pg; rw [mul_add,ex,ey,ez,e]
    · right; left; apply Nat.eq_of_mul_eq_mul_left pg; rw [mul_add,ex,ez,ey,e]
    · right; right; apply Nat.eq_of_mul_eq_mul_left pg; rw [mul_add,ey,ez,ex,e]
  obtain ⟨a,b,c,pa,pb,s,cp,kind,prod,l,r⟩ :=
    orient (pos x hx ex) (pos y hy ey) (pos z hz ez) (Nat.coprime_div_gcd_div_gcd pg) div
  refine ⟨a,b,c,pa,pb,s,cp,kind,?_,?_,?_⟩
  · rw [prod]
    exact mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd dx) (Nat.div_dvd_of_dvd dy))
      (Nat.div_dvd_of_dvd dz)
  · exact ex ▸ (Nat.mul_le_mul small l : g*(x/g) ≤ 4*c)
  · exact ez ▸ (Nat.mul_le_mul small r : g*(z/g) ≤ 4*c)

private theorem traceBudget {v q d u n o : ℕ}
    (vp : 0<v) (qp : 0<q) (dp : 0<d) (up : 0<u) (op : 0<o)
    (cp : v.Coprime (q^n))
    (tri : v^2+4*q^n=d*u^2 ∨ v^2+d*u^2=4*q^n ∨ 4*q^n+d*u^2=v^2)
    (outside : ∀ p, Nat.Prime p → p ∣ u → ¬p ∣ d → ¬p ∣ o → p^2 ∣ u) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧
      matchesLucas (v^2) (4*q^n) (d*u^2) a b c ∧
      (radical (a*b*c))^2 ≤ 4*c*(q*d)^2 * (o*u) ∧
      v^2 ≤ 4*c ∧ d*u^2 ≤ 4*c := by
  by_cases e : 2 ∣ v
  · have small : (v^2).gcd (4*q^n) ≤ 4 :=
      Nat.le_of_dvd (by decide) (((cp.pow_left 2).coprime_dvd_left
        (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
    obtain ⟨a,b,c,pa,pb,s,co,kind,dv,l,h⟩ :=
      identify (by positivity) (by positivity) (by positivity) small tri
    refine ⟨a,b,c,pa,pb,s,co,kind,(payTriple vp qp dp up op (dvd_refl _) e dv outside).trans ?_,l,h⟩
    rw [mul_assoc v q d,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)
  · have co : (v^2).Coprime (4*q^n) := by
      have h := (Nat.prime_two.coprime_iff_not_dvd.mpr e).symm
      exact ((h.pow_right 2).mul_right cp).pow_left 2
    obtain ⟨a,b,c,pa,pb,s,co',kind,prod,l,h⟩ :=
      orient (by positivity) (by positivity) (by positivity) co tri
    have x : (2*v)^2 ≤ 4*c := by rw [mul_pow];exact Nat.mul_le_mul_left _ l
    refine ⟨a,b,c,pa,pb,s,co',by simpa [matchesLucas,co.gcd_eq_one] using kind,(payTriple (w := 2*v) (by positivity) qp dp up op
      (dvd_mul_left _ _) (dvd_mul_right _ _) (dvd_of_eq prod) outside).trans ?_,by omega,by omega⟩
    rw [mul_assoc (2*v) q d,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ x)

private theorem normalized {R c q d o u : ℕ}
    (cost : R^2 ≤ 4*c*(q*d)^2 * (o*u)) (disc : d*u^2 ≤ 4*c) :
    R^4 ≤ 64*c^3*q^4*d^3*o^2 := by
  calc
    R^4 = (R^2)^2 := by ring
    _ ≤ (4*c*(q*d)^2 * (o*u))^2 := Nat.pow_le_pow_left cost _
    _ = (16*c^2*q^4*d^3*o^2)*(d*u^2) := by ring
    _ ≤ (16*c^2*q^4*d^3*o^2)*(4*c) := Nat.mul_le_mul_left _ disc
    _ = 64*c^3*q^4*d^3*o^2 := by ring

theorem sharpBridge28 {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 3 < n)
    (fail : ¬NewPrime P Q n) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧
      fromLucas P Q n a b c ∧
      (radical (a*b*c))^4 ≤
      64*c^3*Q.natAbs^4*(P^2-4*Q).natAbs^3*(old P Q n (factors n))^2 ∧
      (V P Q n).natAbs^2 ≤ 4*c ∧
      (P^2-4*Q).natAbs*(U P Q n).natAbs^2 ≤ 4*c := by
  have pos : 0<n := by omega
  have u := hp.2.2.2.2 n pos
  let o := old P Q n (factors n)
  have d : o ∣ (U P Q n).natAbs :=
    (old_dvd (fun q h => ((factors_complete pos q).mp h).2)).1
  have up := Int.natAbs_pos.mpr u
  have op : 0 < o := Nat.pos_of_dvd_of_pos d up
  obtain ⟨hv,_,eq⟩ := powerPair hp pos
  have cp' := Int.isCoprime_iff_nat_coprime.mp hv.2.2.1
  rw [Int.natAbs_pow] at cp'
  have tri : (V P Q n).natAbs ^ 2 + 4 * Q.natAbs ^ n =
       (P^2-4*Q).natAbs * (U P Q n).natAbs ^ 2 ∨
       (V P Q n).natAbs ^ 2 + (P^2-4*Q).natAbs * (U P Q n).natAbs ^ 2 =
       4 * Q.natAbs ^ n ∨
       4 * Q.natAbs ^ n + (P^2-4*Q).natAbs * (U P Q n).natAbs ^ 2 =
       (V P Q n).natAbs ^ 2 := by
    have tr (x y z : ℤ) (xx : 0 ≤ x) (he : x-y=z) :
        x.natAbs+y.natAbs=z.natAbs ∨ x.natAbs+z.natAbs=y.natAbs ∨
        y.natAbs+z.natAbs=x.natAbs := by omega
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show (4:ℤ).natAbs = 4 from rfl] using
      tr _ _ _ (sq_nonneg _) eq
  have vp := Int.natAbs_pos.mpr hv.1
  have qp := Int.natAbs_pos.mpr hp.2.1
  have dp := Int.natAbs_pos.mpr hp.2.2.2.1
  obtain ⟨a,b,c,pa,pb,s,co,kind,cost,l,h⟩ :=
    traceBudget vp qp dp up op cp' tri (outside28 hn fail)
  exact ⟨a,b,c,pa,pb,s,co,kind,normalized cost h,l,h⟩

theorem normalizedLog {R c q d o : ℕ} (cp : 0<c) (qp : 0<q) (dp : 0<d) (op : 0<o)
    (cost : R^4 ≤ 64*c^3*q^4*d^3*o^2) :
    4*log R ≤ 3*log c + 4*log q + 3*log d + 2*log o + 6*log 2 := by
  by_cases h : R = 0
  · rw [h,Nat.cast_zero,log_zero,mul_zero]
    have aux (t : ℕ) (p : 0<t) : 0 ≤ log t := log_nonneg (Nat.one_le_cast.mpr p)
    linarith only [aux c cp,aux q qp,aux d dp,aux o op,log_two_gt_d9]
  have cast := Nat.cast_le (α := ℝ) |>.mpr cost
  push_cast at cast
  have rp := Nat.pos_of_ne_zero h
  have l := log_le_log (by positivity) cast
  repeat rw [log_mul (by positivity) (by positivity)] at l
  simp only [log_pow,Nat.cast_ofNat] at l
  have ll : log 64 = 6 * log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num,log_pow,Nat.cast_ofNat]
  linarith only [l,ll]

#print axioms sharpBridge28
#print axioms normalizedLog
end Granville.RationalTriple
