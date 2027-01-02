import RationalTriple

noncomputable section
namespace Granville.RationalTriple
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open LayerPrimitive ExceptionAudit LucasTwist Real LucasContact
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

theorem payTriple {v q d u n o z w : ℕ} (hw : 0<w) (qp : 0<q) (dp : 0<d)
    (up : 0<u) (op : 0<o) (vw : v ∣ w) (tw : 2 ∣ w)
    (dv : z ∣ v^2 * (4*q^n) * (d*u^2))
    (outside : ∀ p, Nat.Prime p → p ∣ u → ¬p ∣ d → ¬p ∣ o → p^2 ∣ u) :
    radical z ^ 2 ≤ (w*q*d)^2 * (o*u) := by
  apply Nat.le_of_dvd (by positivity)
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

theorem outside28 {P Q : ℤ} {n : ℕ} (hn : 3 < n) (fail : ¬NewPrime P Q n) :
    ∀ p, Nat.Prime p → p ∣ (U P Q n).natAbs → ¬p ∣ (P^2-4*Q).natAbs →
      ¬p ∣ old P Q n (factors n) → p^2 ∣ (U P Q n).natAbs := by
  intro p pr hit hd ho
  have np : 0 < n := by omega
  have hp := Nat.prime_def.mp pr
  have h := cast_dvd.mp hit
  have d := mt cast_dvd.mpr hd
  have first := (maximal np hp d h).mpr (fun q hq qn hq' => ho
    (dvd_trans (cast_dvd.mpr hq') (mem_old ((factors_complete np q).mpr ⟨hq,qn⟩))))
  by_contra ns
  exact fail (new_prime hn ⟨p,hp,d,first,h,mt intpow.mpr ns⟩)
theorem bridge28 {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 30 < n)
    (fail : ¬NewPrime P Q n) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧
      (radical (a*b*c))^2 ≤
      (2*(V P Q n).natAbs*Q.natAbs*(P^2-4*Q).natAbs)^2 *
       (old P Q n (factors n)*(U P Q n).natAbs) ∧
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
  have small : ((V P Q n).natAbs^2).gcd (4*Q.natAbs^n) ≤ 4 :=
    Nat.le_of_dvd (by decide) (((cp'.pow_left 2).coprime_dvd_left
      (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
  obtain ⟨a,b,c,pa,pb,s,co,dv,l,h⟩ :=
    RationalTriple.reduce (by positivity) (by positivity) (by positivity) small tri
  exact ⟨a,b,c,pa,pb,s,co,payTriple (by positivity) qp dp up op
    (dvd_mul_left _ _) (dvd_mul_right _ _) dv (outside28 (by omega) fail),l,h⟩

#print axioms bridge28
end Granville.RationalTriple
