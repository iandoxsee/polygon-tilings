import Exact28
import Pressure28

noncomputable section
namespace Granville.Cofactor29
open Real LayerPrimitive LucasContact ExceptionAudit LucasTwist RationalTriple
open OAI.NumberTheory.ABC

def traceCharge (v : ℕ) : ℕ := if 2 ∣ v then v else 2*v

def basis (P Q : ℤ) (n : ℕ) :=
  traceCharge (V P Q n).natAbs * Q.natAbs * (P^2-4*Q).natAbs

def mass (P Q : ℤ) (n : ℕ) :=
  basis P Q n ^ 2 * (old P Q n (factors n) * (U P Q n).natAbs)

variable {P Q : ℤ} {n a b c : ℕ}

private theorem data {v q d u : ℕ}
    (cp : v.Coprime (q^n))
    (tri : v^2+4*q^n=d*u^2 ∨ v^2+d*u^2=4*q^n ∨ 4*q^n+d*u^2=v^2)
    (s : a+b=c) (kind : matchesLucas (v^2) (4*q^n) (d*u^2) a b c) :
    a*b*c ∣ v^2 * (4*q^n) * (d*u^2) ∧ u ∣ 4*(a*b*c) ∧
    traceCharge v ^ 2 ≤ 4*c ∧ d*u^2 ≤ 4*c := by
  let x := v^2
  let y := 4*q^n
  let z := d*u^2
  let g := x.gcd y
  have hg : g ∣ 4 := ((cp.pow_left 2).coprime_dvd_left
    (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dy : g ∣ y := Nat.gcd_dvd_right _ _
  have dz : g ∣ z := by
    change x+y=z ∨ x+z=y ∨ y+z=x at tri
    rcases tri with e|e|e
    · exact e ▸ dvd_add dx dy
    · rw [← e] at dy
      exact (Nat.dvd_add_right dx).mp dy
    · rw [← e] at dx
      exact (Nat.dvd_add_right dy).mp dx
  have e : a*b*c = x/g*(y/g)*(z/g) ∧ x/g ≤ c ∧ z/g ≤ c := by
    change places (x/g) (y/g) (z/g) a b c at kind
    have l := (Nat.le_add_right a b).trans_eq s
    have r := (Nat.le_add_left b a).trans_eq s
    rcases kind with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,l,le_rfl⟩
    · exact ⟨by ring,l,r⟩
    · exact ⟨by ring,le_rfl,l⟩
  rw [e.1]
  refine ⟨mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd dx) (Nat.div_dvd_of_dvd dy))
    (Nat.div_dvd_of_dvd dz),?_,?_,?_⟩
  · have h : u ∣ z := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
    exact dvd_trans (dvd_trans h (dvd_of_eq (Nat.mul_div_cancel' dz).symm))
      (mul_dvd_mul hg (dvd_mul_left _ _))
  · unfold traceCharge
    split
    · exact (Nat.mul_div_cancel' dx).symm.trans_le
        (Nat.mul_le_mul (Nat.le_of_dvd (by decide) hg) e.2.1 : g*(x/g) ≤ 4*c)
    · next odd =>
      have h := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm
      have co : x.Coprime y := ((h.pow_right 2).mul_right cp).pow_left 2
      have one : g = 1 := co.gcd_eq_one
      have l := e.2.1
      rw [one,Nat.div_one] at l
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ l
  · exact (Nat.mul_div_cancel' dz).symm.trans_le
      (Nat.mul_le_mul (Nat.le_of_dvd (by decide) hg) e.2.2 : g*(z/g) ≤ 4*c)

/-- Every prime supporting a radical can be paid twice, prime by prime. -/
private theorem pay {w z : ℕ}
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ z → p^2 ∣ w) : radical z ^ 2 ∣ w := by
  suffices aux : ∀ S : Finset ℕ, S ⊆ z.primeFactors → (∏ p ∈ S, p)^2 ∣ w from
    aux _ (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p t nmem ih =>
    intro sub
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp (sub (Finset.mem_insert_self _ _))
    have st : t ⊆ z.primeFactors := fun q hq => sub (Finset.mem_insert_of_mem hq)
    have cp : p.Coprime (∏ q ∈ t,q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      apply (Nat.coprime_primes pr (Nat.mem_primeFactors.mp (st hq)).1).mpr
      exact fun e => nmem (e.symm ▸ hq)
    rw [Finset.prod_insert nmem,mul_pow]
    exact (cp.pow 2 2).mul_dvd_of_dvd_of_dvd (h p pr d) (ih st)

private theorem payDiv {v q d u n o z w : ℕ}
    (vw : v ∣ w) (tw : 2 ∣ w)
    (dv : z ∣ v^2 * (4*q^n) * (d*u^2))
    (outside : ∀ p, Nat.Prime p → p ∣ u → ¬p ∣ d → ¬p ∣ o → p^2 ∣ u) :
    radical z ^ 2 ∣ (w*q*d)^2 * (o*u) := by
  apply pay
  intro p pr h
  have help (a : p ∣ w*q*d) : p^2 ∣ (w*q*d)^2*(o*u) :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd a _) _
  have ww (a : p ∣ w) := help (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a _) _)
  rcases pr.dvd_mul.mp (dvd_trans h dv) with hl|hr
  · rcases pr.dvd_mul.mp hl with hx|hy
    · exact ww (dvd_trans (pr.dvd_of_dvd_pow hx) vw)
    rcases pr.dvd_mul.mp hy with hf|hq
    · have hh : p ∣ 2^2 := hf
      exact ww (dvd_trans (pr.dvd_of_dvd_pow hh) tw)
    exact help (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow hq) _) _)
  rcases pr.dvd_mul.mp hr with hd|hu
  · exact help (dvd_mul_of_dvd_right hd _)
  have hit := pr.dvd_of_dvd_pow hu
  by_cases d1 : p ∣ d
  · exact help (dvd_mul_of_dvd_right d1 _)
  apply dvd_mul_of_dvd_right
  by_cases o1 : p ∣ o
  · rw [sq]
    exact mul_dvd_mul o1 hit
  exact dvd_mul_of_dvd_right (outside p pr hit d1 o1) _

theorem triple (hp : Admissible P Q) (hn : 3<n) (pa : 0<a) (pb : 0<b)
    (s : a+b=c) (kind : fromLucas P Q n a b c) :
    (¬NewPrime P Q n ↔ radical (a*b*c)^2 ∣ mass P Q n) ∧
    mass P Q n ^ 2 ≤ 64*c^3*Q.natAbs^4*(P^2-4*Q).natAbs^3*
       old P Q n (factors n)^2 ∧
    (V P Q n).natAbs^2 ≤ 4*c ∧
    (P^2-4*Q).natAbs*(U P Q n).natAbs^2 ≤ 4*c := by
  have pos : 0<n := by omega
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
  obtain ⟨dv,uz,tr,du⟩ := data cp' tri s kind
  have pc : 0<c := by omega
  let v := (V P Q n).natAbs
  let w := traceCharge v
  have vw : v ∣ w := by unfold w traceCharge;split <;> simp
  have tw : 2 ∣ w := by unfold w traceCharge;split <;> first | assumption | exact dvd_mul_right _ _
  have wt : w ∣ 2*v := by unfold w traceCharge;split <;> simp
  have vp := Int.natAbs_pos.mpr hv.1
  have wp : 0 < w := Nat.pos_of_dvd_of_pos wt (by unfold v; positivity)
  refine ⟨⟨fun bad => payDiv vw tw dv (outside28 hn bad),fun d =>
    (exactABC hp hn (by positivity) dv uz).mpr (dvd_trans d ?_)⟩,?_,
    (Nat.pow_le_pow_left (Nat.le_of_dvd wp vw) _).trans tr,du⟩
  · exact mul_dvd_mul (pow_dvd_pow_of_dvd (mul_dvd_mul
      (mul_dvd_mul wt (dvd_refl _)) (dvd_refl _)) _) (dvd_refl _)
  · unfold mass basis
    change (w*Q.natAbs*(P^2-4*Q).natAbs |> fun t => t^2*(old P Q n (factors n)*(U P Q n).natAbs))^2 ≤ _
    change w^2 ≤ 4*c at tr
    generalize Q.natAbs = q
    generalize (P^2-4*Q).natAbs = d at du ⊢
    generalize (U P Q n).natAbs = u at du ⊢
    generalize old P Q n (factors n) = o
    calc
      _ = (w^2)^2 * q^4 * d^3 * o^2 * (d*u^2) := by ring
      _ ≤ (4*c)^2 * q^4 * d^3 * o^2 * (4*c) := by gcongr
      _ = _ := by ring
#print axioms triple

theorem massPos (hp : Admissible P Q) (hn : 0<n) : 0<mass P Q n := by
  have up := Int.natAbs_pos.mpr (hp.2.2.2.2 n hn)
  have vp := Int.natAbs_pos.mpr (powerPair hp hn).1.1
  have qp := Int.natAbs_pos.mpr hp.2.1
  have dp := Int.natAbs_pos.mpr hp.2.2.2.1
  have op : 0 < old P Q n (factors n) := Nat.pos_of_dvd_of_pos
    (old_dvd (fun q h => ((factors_complete hn q).mp h).2)).1 up
  unfold mass basis traceCharge
  split <;> positivity

/-- Exact residual quotient, with its square class retained. -/
def residual (P Q : ℤ) (n a b c J : ℕ) :=
  mass P Q n = radical (a*b*c)^2 * J

theorem residualPos (hp : Admissible P Q) (hn : 0<n) {J : ℕ}
    (h : residual P Q n a b c J) : 0 < radical (a*b*c) ∧ 0<J := by
  have m := massPos hp hn
  rw [show mass P Q n = _ from h] at m
  exact ⟨Nat.pos_of_ne_zero (by intro z; simp [z] at m),Nat.pos_of_mul_pos_left m⟩

private lemma dropFactor {a b : ℕ} (ha : 0 < a) : Square (a^2*b) ↔ Square b := by
  constructor
  · rintro ⟨z,e⟩
    rw [← sq] at e
    have d := (Nat.pow_dvd_pow_iff (a:=a) (b:=z) (by decide : 2 ≠ 0)).mp ⟨b,e.symm⟩
    obtain ⟨u,rfl⟩ := d
    rw [mul_pow] at e
    exact ⟨u,(Nat.mul_left_cancel (pow_pos ha _) e).trans (sq u)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨a*u,by rw [sq]; ac_rfl⟩

theorem transfer (hp : Admissible P Q) (hn : 0<n) {J : ℕ}
    (h : residual P Q n a b c J) :
    Obstruction n (last P Q n) ↔ Obstruction n J := by
  have rp := (residualPos hp hn h).1
  let B := basis P Q n * old P Q n (factors n)
  have eq : B^2 * last P Q n = radical (a*b*c)^2 * J := by
    rw [← show mass P Q n = _ from h]
    unfold B mass
    rw [← Audit28.old_last hn]
    ring
  have bp : 0 < B := Nat.pos_of_ne_zero (by
    intro z
    have m := massPos hp hn
    rw [show mass P Q n = _ from h, ← eq,z] at m
    simp at m)
  have equiv (r : ℕ) : Square (r * last P Q n) ↔ Square (r * J) := by
    rw [← dropFactor bp, mul_left_comm, eq, mul_left_comm, dropFactor rp]
  have plain := equiv 1
  rw [one_mul,one_mul] at plain
  unfold Obstruction
  simp only [plain,equiv]

theorem exactOdd (hp : Admissible P Q) (hn : 12<n) (pa : 0<a) (pb : 0<b)
    (s : a+b=c) (kind : fromLucas P Q n a b c) :
    ¬HasWitness P Q n ↔ ∃ J, residual P Q n a b c J ∧ Obstruction n J := by
  have pos : 0<n := by omega
  have cp : LucasDiscriminant.Coprime P Q := by
    intro p pr h k
    have z : _root_.Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr
      (by rw [Int.natAbs_natCast]; exact Nat.prime_def.mpr pr)
    exact z.not_isUnit (hp.2.2.1.isUnit_of_dvd' h k)
  have cert := (exact_tests cp hn (hp.2.2.2.2 n pos)).1
  constructor
  · intro fail
    have simple : ¬NewPrime P Q n := by
      rintro ⟨p,pr,_,_,d,f,u,v⟩
      exact fail (SimpleWitness.hasWitness ⟨p,Nat.prime_def.mp pr,d,f,u,v⟩)
    obtain ⟨J,e⟩ := (triple hp (by omega) pa pb s kind).1.mp simple
    exact ⟨J,e,(transfer hp pos e).mp (by by_contra no; exact fail (cert.mpr no))⟩
  · rintro ⟨J,e,t⟩ hw
    exact cert.mp hw ((transfer hp pos e).mpr t)

#print axioms exactOdd
end Granville.Cofactor29
