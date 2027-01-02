import PowerDescent
import ExceptionAudit
import Rational27.Effective.Rational.Deduction
import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing
import Rational27.Effective.OneTarget

noncomputable section
namespace Granville.RationalTriple
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open LayerPrimitive ExceptionAudit LucasTwist Real

theorem rationalABC : LogRadicalBound :=
  Rational.log_radical_bound_of_nonvanishing Line.nonvanishing one_target

private theorem orient {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (cp : x.Coprime y) (eq : x+y=z ∨ x+z=y ∨ y+z=x) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧ a*b*c=x*y*z ∧ x ≤ c ∧ z ≤ c := by
  rcases eq with h|h|h
  · exact ⟨x,y,z,hx,hy,h,cp,rfl,by omega,by omega⟩
  · rw [← h, Nat.coprime_self_add_right] at cp
    exact ⟨x,z,y,hx,hz,h,cp,by ring,by omega,by omega⟩
  · rw [← h, Nat.coprime_self_add_left] at cp
    exact ⟨z,y,x,hz,hy,by omega,cp,by ring,by omega,by omega⟩

theorem reduce {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (small : x.gcd y ≤ 4) (eq : x+y=z ∨ x+z=y ∨ y+z=x) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧ a*b*c ∣ x*y*z ∧ x ≤ 4*c ∧ z ≤ 4*c := by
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
  obtain ⟨a,b,c,pa,pb,s,cp,prod,l,r⟩ :=
    orient (pos x hx ex) (pos y hy ey) (pos z hz ez) (Nat.coprime_div_gcd_div_gcd pg) div
  refine ⟨a,b,c,pa,pb,s,cp,?_,?_,?_⟩
  · rw [prod]
    exact mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd dx) (Nat.div_dvd_of_dvd dy))
      (Nat.div_dvd_of_dvd dz)
  · exact ex ▸ (Nat.mul_le_mul small l : g*(x/g) ≤ 4*c)
  · exact ez ▸ (Nat.mul_le_mul small r : g*(z/g) ≤ 4*c)

private theorem rad_le {k w : ℕ} (pw : 0<w)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ k → p ∣ w) : radical k ≤ w := by
  have sub : k.primeFactors ⊆ w.primeFactors := by
    intro p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,h p pr d,pw.ne'⟩
  exact Nat.le_of_dvd pw (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
    (Nat.prod_primeFactors_dvd w))

theorem prepare {v q d u o y n : ℕ} (vp : 0<v) (qp : 0<q) (dp : 0<d) (up : 0<u)
    (yp : 0<y) (op : 0<o) (hit : u ∣ o*y^2) (cop : v.Coprime (q^n))
    (eq : v^2+4*q^n=d*u^2 ∨ v^2+d*u^2=4*q^n ∨ 4*q^n+d*u^2=v^2) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧
    radical (a*b*c) ≤ 4*v*q*d*(o*y) ∧ v^2 ≤ 4*c ∧ d*u^2 ≤ 4*c := by
  have small : (v^2).gcd (4*q^n) ≤ 4 :=
    Nat.le_of_dvd (by decide) (((cop.pow_left 2).coprime_dvd_left
      (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
  obtain ⟨a,b,c,ha,hb,hc,cp,dvd,l,r⟩ :=
    reduce (by positivity) (by positivity) (by positivity) small eq
  refine ⟨a,b,c,ha,hb,hc,cp,rad_le (by positivity) ?_,l,r⟩
  intro p pr h
  rcases pr.dvd_mul.mp (dvd_trans h dvd) with h1|h1
  · rcases pr.dvd_mul.mp h1 with h2|h2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow h2) _) _) _) _
    rcases pr.dvd_mul.mp h2 with h3|h3
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left h3 _) _) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow h3) _) _) _
  rcases pr.dvd_mul.mp h1 with h2|h2
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _
  apply dvd_mul_of_dvd_right
  rcases pr.dvd_mul.mp (dvd_trans (pr.dvd_of_dvd_pow h2) hit) with h3|h3
  · exact dvd_mul_of_dvd_left h3 _
  exact dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow h3) _


theorem bridge {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 30 < n)
    (fail : ¬HasWitness P Q n) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧
      (radical (a*b*c))^2 ≤
      (4*(V P Q n).natAbs*Q.natAbs*(P^2-4*Q).natAbs)^2 *
       (old P Q n (factors n)*n*(U P Q n).natAbs) ∧
      (V P Q n).natAbs^2 ≤ 4*c ∧
      (P^2-4*Q).natAbs*(U P Q n).natAbs^2 ≤ 4*c := by
  have pos : 0<n := by omega
  have cp : LucasDiscriminant.Coprime P Q := by
    intro p pr h k
    have z : _root_.Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr
      (by rw [Int.natAbs_natCast]; exact Nat.prime_def.mpr pr)
    exact z.not_isUnit (hp.2.2.1.isUnit_of_dvd' h k)
  have u := hp.2.2.2.2 n pos
  have ob : Obstruction n (last P Q n) := by
    by_contra no
    exact fail ((exact_tests cp (by omega : 12 < n) u).1.mpr no)
  let o := old P Q n (factors n)
  have d : o ∣ (U P Q n).natAbs :=
    (old_dvd (fun q h => ((factors_complete pos q).mp h).2)).1
  have fct : o * last P Q n = (U P Q n).natAbs := Nat.mul_div_cancel' d
  have up := Int.natAbs_pos.mpr u
  have op : 0 < o := Nat.pos_of_dvd_of_pos d up
  obtain ⟨r,y,rp,rn,hy⟩ : ∃ r y : ℕ, 0 < r ∧ r ≤ n ∧ r * last P Q n = y^2 := by
    rcases ob with ⟨y,hy⟩|⟨r,hr,y,hy⟩
    · exact ⟨1,y,by decide,pos,by rw [one_mul,hy,sq]⟩
    · exact ⟨r,y,lt_trans Nat.zero_lt_one hr.1.1,Nat.le_of_dvd pos hr.2.1,by rw [hy,sq]⟩
  have factor : o*y^2 = (U P Q n).natAbs*r := by rw [←hy,←fct];ring
  have yp : 0<y := by
    by_contra! bad
    have z := Nat.mul_pos up rp
    rw [← factor, Nat.eq_zero_of_le_zero bad] at z
    simp at z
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
  obtain ⟨a,b,c,pa,pb,s,co,rad,l,h⟩ := prepare (Int.natAbs_pos.mpr hv.1)
    (Int.natAbs_pos.mpr hp.2.1) (Int.natAbs_pos.mpr hp.2.2.2.1) up yp op
    (by rw [factor]; exact dvd_mul_right _ _) cp' tri
  refine ⟨a,b,c,pa,pb,s,co,(Nat.pow_le_pow_left rad 2).trans ?_,l,h⟩
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  calc
    (o*y)^2 = o*(o*y^2) := by ring
    _ = o*r*(U P Q n).natAbs := by rw [factor];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rn)

#print axioms bridge
#print axioms rationalABC
#print axioms prepare
end Granville.RationalTriple
