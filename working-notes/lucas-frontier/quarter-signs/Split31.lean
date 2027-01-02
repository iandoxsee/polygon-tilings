import Digit30
import Mathlib.Algebra.GCDMonoid.Basic

namespace Granville.Split31
open LayerPrimitive Audit27 Audit28 ExceptionAudit Permutation29

variable {P Q : ℤ} {X Y n g T k : ℕ}

/-- A split certificate may be provided by any partition of the signed
cyclotomic product. No primitive prime can occur in both pieces. -/
def Separated (X Y T : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ T → p ∣ X → ¬p ∣ Y

theorem extract (t : 0<T) (cp : g.Coprime T)
    (sep : Separated X Y T) (prod : X*Y = (g*T)^4) :
    ∃ a b d e : ℕ, a*b=T ∧ a.Coprime b ∧ d*e=g^4 ∧
       X=d*a^4 ∧ Y=e*b^4 := by
  let A := X.gcd (T^4)
  let B := Y.gcd (T^4)
  let d := X.gcd (g^4)
  let e := Y.gcd (g^4)
  have cop : (g^4).Coprime (T^4) := (cp.pow_left _).pow_right _
  rw [mul_pow] at prod
  have x : d*A=X := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime cop).mpr
    (prod ▸ dvd_mul_right X Y)
  have y : e*B=Y := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime cop).mpr
    (prod ▸ dvd_mul_left Y X)
  have ab : A.Coprime B := by
    apply Nat.coprime_of_dvd
    intro p pr i j
    exact sep p pr (pr.dvd_of_dvd_pow (dvd_trans i (Nat.gcd_dvd_right ..)))
      (dvd_trans i (Nat.gcd_dvd_left ..)) (dvd_trans j (Nat.gcd_dvd_left ..))
  have da : A*B ∣ T^4 := ab.mul_dvd_of_dvd_of_dvd
    (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
  have rel : d*e*(A*B)=g^4*T^4 := by
    rw [mul_mul_mul_comm,x,y,prod]
  have back : T^4 ∣ A*B := by
    have z : (T^4).Coprime (d*e) := Nat.Coprime.mul_right
      (cop.symm.coprime_dvd_right (Nat.gcd_dvd_right ..))
      (cop.symm.coprime_dvd_right (Nat.gcd_dvd_right ..))
    exact z.dvd_of_dvd_mul_left (rel.symm ▸ dvd_mul_left (T^4) (g^4))
  have eq := Nat.dvd_antisymm da back
  rw [eq] at rel
  have de := Nat.eq_of_mul_eq_mul_right (pow_pos t 4) rel
  have root {a b : ℕ} (c : a.Coprime b) (h : a*b=T^4) : ∃ z, a=z^4 := by
    apply exists_eq_pow_of_mul_eq_pow _ h
    change IsUnit (Nat.gcd a b)
    rw [c.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a,ha⟩ := root ab eq
  obtain ⟨b,hb⟩ := root ab.symm ((mul_comm ..).trans eq)
  rw [ha,hb,← mul_pow] at eq
  refine ⟨a,b,d,e,(Nat.pow_left_injective (by decide : 4≠0)) eq,?_,de,by rw [← ha,x],by rw [← hb,y]⟩
  rw [ha,hb] at ab
  exact (ab.coprime_dvd_left (dvd_pow_self _ (by decide : 4≠0))).coprime_dvd_right
    (dvd_pow_self _ (by decide : 4≠0))

lemma primitive_coprime (hp : Admissible P Q) (hn : 12<n) :
    n.Coprime (payload P Q n) := by
  apply Nat.coprime_of_dvd
  intro p pr pn h
  exact (prime_data hp hn (Nat.prime_def.mp pr) h).1 pn

theorem actual_split (hp : Admissible P Q) (hn : 30<n)
    (sep : Separated X Y (payload P Q n)) (prod : X*Y = last P Q n ^ 4) :
    ∃ a b d e : ℕ, a*b=payload P Q n ∧ a.Coprime b ∧
      d*e=(n.gcd (last P Q n))^4 ∧ X=d*a^4 ∧ Y=e*b^4 := by
  have h := Rigidity29.payload_positive hp hn

  apply extract h ((primitive_coprime hp (by omega : 12<n)).coprime_dvd_left
    (Nat.gcd_dvd_left ..)) sep
  exact prod.trans (congrArg (fun x : ℕ => x^4) (Audit27.split n (last P Q n)))

/-- The global square would have to split into independent eighth powers
after distributing only the index correction. -/
theorem eighth (hp : Admissible P Q) (hn : 30<n)
    (sep : Separated X Y (payload P Q n)) (prod : X*Y = last P Q n ^ 4)
    (bad : ¬HasWitness P Q n) :
    ∃ u v d e : ℕ, (u*v)^2=payload P Q n ∧ u.Coprime v ∧
      d*e=(n.gcd (last P Q n))^4 ∧ X=d*u^8 ∧ Y=e*v^8 := by
  obtain ⟨a,b,d,e,r,c,z,x,y⟩ := actual_split hp hn sep prod
  have s : Square (payload P Q n) := by
    by_contra no
    exact bad ((clean_iff hp (by omega)).mpr no)
  obtain ⟨m,h⟩ := s
  rw [← sq] at h
  have root {a b : ℕ} (c : a.Coprime b) (l : a*b=m^2) : ∃ u, a=u^2 := by
    apply exists_eq_pow_of_mul_eq_pow _ l
    change IsUnit (Nat.gcd a b)
    rw [c.gcd_eq_one]
    exact isUnit_one
  obtain ⟨u,rfl⟩ := root c (r.trans h)
  obtain ⟨v,rfl⟩ := root c.symm ((mul_comm ..).trans (r.trans h))
  refine ⟨u,v,d,e,by rw [mul_pow,r],?_,z,by rw [x,← pow_mul],by rw [y,← pow_mul]⟩
  exact (c.coprime_dvd_left (dvd_pow_self _ (by decide : 2≠0))).coprime_dvd_right
    (dvd_pow_self _ (by decide : 2≠0))

#print axioms extract
#print axioms actual_split
#print axioms eighth
end Granville.Split31
