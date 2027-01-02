import Normal28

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

variable {P Q : ℤ} {n : ℕ}

/-- The square of the radical divides precisely when there is no simple primitive prime. -/
theorem exactU (hp : Admissible P Q) (hn : 3 < n) :
    ¬NewPrime P Q n ↔
      radical (U P Q n).natAbs ^ 2 ∣
      (P^2-4*Q).natAbs * old P Q n (factors n) * (U P Q n).natAbs := by
  have np : 0<n := by omega
  constructor
  · intro bad
    apply pay
    intro p pr hit
    by_cases h : p ∣ (P^2-4*Q).natAbs * old P Q n (factors n)
    · rw [sq]
      exact mul_dvd_mul h hit
    apply dvd_mul_of_dvd_right
    exact outside28 hn bad p pr hit (fun hd => h (dvd_mul_of_dvd_left hd _))
      (fun ho => h (dvd_mul_of_dvd_right ho _))
  · rintro h ⟨p,pr,_,_,hd,first,hit,off⟩
    have hz := (Int.natAbs_pos.mpr (hp.2.2.2.2 n np)).ne'
    have dp : p ∈ (U P Q n).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pr,cast_dvd.mpr hit,hz⟩
    have dr : p ∣ radical (U P Q n).natAbs := Finset.dvd_prod_of_mem id dp
    have clean := (avoid np (Nat.prime_def.mp pr) hit (factors_complete np)).mpr ⟨hd,first⟩
    have oo := (old_dvd (P := P) (Q := Q) (fun q hq => ((factors_complete np q).mp hq).2)).2
    have co := (pr.coprime_iff_not_dvd.mpr (mt cast_dvd.mp hd)).mul_right
      (pr.coprime_iff_not_dvd.mpr (fun d => clean (dvd_trans d oo)))
    exact off (intpow.mp ((co.pow_left 2).dvd_of_dvd_mul_left
      (dvd_trans (pow_dvd_pow_of_dvd dr _) h)))

/-- The corresponding exact criterion for any product of the oriented reduced
triple. The Lucas factor u divides four times that product. -/
theorem exactABC (hp : Admissible P Q) (hn : 3 < n) {z : ℕ} (zp : 0<z)
    (dz : z ∣ (V P Q n).natAbs^2 * (4*Q.natAbs^n) *
      ((P^2-4*Q).natAbs*(U P Q n).natAbs^2))
    (uz : (U P Q n).natAbs ∣ 4*z) :
    ¬NewPrime P Q n ↔
      radical z ^ 2 ∣ (2*(V P Q n).natAbs*Q.natAbs*(P^2-4*Q).natAbs)^2 *
        (old P Q n (factors n)*(U P Q n).natAbs) := by
  have np : 0<n := by omega
  have four (p : ℕ) (pr : Nat.Prime p) (d : p ∣ 4) : p ∣ 2 :=
    pr.dvd_of_dvd_pow (show p ∣ 2^2 from d)
  constructor
  · intro bad
    have dd := (exactU hp hn).mp bad
    apply pay
    intro p pr hit
    have help (h : p ∣ 2*(V P Q n).natAbs*Q.natAbs*(P^2-4*Q).natAbs) :
        p^2 ∣ (2*(V P Q n).natAbs*Q.natAbs*(P^2-4*Q).natAbs)^2 *
          (old P Q n (factors n)*(U P Q n).natAbs) :=
      dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h _) _
    rcases pr.dvd_mul.mp (dvd_trans hit dz) with hv|hu
    · rcases pr.dvd_mul.mp hv with h|h
      · exact help (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow h) _) _) _)
      rcases pr.dvd_mul.mp h with h|h
      · exact help (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (four p pr h) _) _) _)
      exact help (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow h) _) _)
    rcases pr.dvd_mul.mp hu with h|h
    · exact help (dvd_mul_of_dvd_right h _)
    have dp : p ∈ (U P Q n).natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_of_dvd_pow h,
        (Int.natAbs_pos.mpr (hp.2.2.2.2 n np)).ne'⟩
    have dr : p ∣ radical (U P Q n).natAbs := Finset.dvd_prod_of_mem id dp
    refine dvd_trans (dvd_trans (pow_dvd_pow_of_dvd dr _) dd) ?_
    rw [Nat.mul_assoc]
    exact mul_dvd_mul (dvd_trans (dvd_mul_left _ _) (dvd_pow_self _ (by decide))) (dvd_refl _)
  · rintro h ⟨p,pr,odd,hq,hd,first,hit,off⟩
    have p2 : ¬p ∣ 2 := fun d => (pr.odd_iff.mp odd).not_gt
      (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d))
    have p4 := mt (four p pr) p2
    have pq := mt cast_dvd.mp hq
    have pv : ¬p ∣ (V P Q n).natAbs := by
      intro hv
      have eq := (powerPair hp np).2.2
      have hh : (p:ℤ) ∣ (P^2-4*Q) * U P Q n ^ 2 :=
        dvd_mul_of_dvd_right (dvd_trans hit (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))) _
      rw [← eq] at hh
      have hh' : (p:ℤ) ∣ 4*Q^n := by
        have hv' := dvd_trans (cast_dvd.mp hv) (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
        simpa using dvd_sub hv' hh
      rw [← cast_dvd,Int.natAbs_mul,Int.natAbs_pow] at hh'
      exact pq (pr.dvd_of_dvd_pow ((pr.dvd_mul.mp hh').resolve_left p4))
    have clean := (avoid np (Nat.prime_def.mp pr) hit (factors_complete np)).mpr ⟨hd,first⟩
    have oo := (old_dvd (P := P) (Q := Q) (fun q hq' => ((factors_complete np q).mp hq').2)).2
    have co := ((((pr.coprime_iff_not_dvd.mpr p2).mul_right
        (pr.coprime_iff_not_dvd.mpr pv)).mul_right (pr.coprime_iff_not_dvd.mpr pq)).mul_right
        (pr.coprime_iff_not_dvd.mpr (mt cast_dvd.mp hd))).pow_right 2
    have oldclean := pr.coprime_iff_not_dvd.mpr (fun d => clean (dvd_trans d oo))
    have pz := (pr.dvd_mul.mp (dvd_trans (cast_dvd.mpr hit) uz)).resolve_left p4
    have dr : p ∣ radical z := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨pr,pz,zp.ne'⟩)
    exact off (intpow.mp ((oldclean.pow_left 2).dvd_of_dvd_mul_left
      ((co.pow_left 2).dvd_of_dvd_mul_left (dvd_trans (pow_dvd_pow_of_dvd dr _) h))))
#print axioms exactU
#print axioms exactABC
private theorem orient {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (cp : x.Coprime y) (eq : x+y=z ∨ x+z=y ∨ y+z=x) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧ a*b*c=x*y*z ∧ x ≤ c ∧ z ≤ c := by
  rcases eq with h|h|h
  · exact ⟨x,y,z,hx,hy,h,cp,rfl,by omega,by omega⟩
  · rw [← h, Nat.coprime_self_add_right] at cp
    exact ⟨x,z,y,hx,hz,h,cp,by ring,by omega,by omega⟩
  · rw [← h, Nat.coprime_self_add_left] at cp
    exact ⟨z,y,x,hz,hy,by omega,cp,by ring,by omega,by omega⟩

private theorem reduceZ {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hg : x.gcd y ∣ 4) (eq : x+y=z ∨ x+z=y ∨ y+z=x) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧ a*b*c ∣ x*y*z ∧ x ≤ 4*c ∧ z ≤ 4*c ∧ z ∣ 4*(a*b*c) := by
  have small := Nat.le_of_dvd (by decide : 0 < 4) hg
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
  refine ⟨a,b,c,pa,pb,s,cp,?_,?_,?_,?_⟩
  · rw [prod]
    exact mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd dx) (Nat.div_dvd_of_dvd dy))
      (Nat.div_dvd_of_dvd dz)
  · exact ex ▸ (Nat.mul_le_mul small l : g*(x/g) ≤ 4*c)
  · exact ez ▸ (Nat.mul_le_mul small r : g*(z/g) ≤ 4*c)
  · rw [prod]
    have d : z/g ∣ x/g*(y/g)*(z/g) := dvd_mul_left _ _
    exact dvd_trans (dvd_of_eq ez.symm) (mul_dvd_mul hg d)

/-- An actual coprime triple whose radical divisibility is equivalent
to the full failure, retaining both inequalities needed by arch. -/
theorem exactTriple (hp : Admissible P Q) (hn : 3 < n) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧
      (V P Q n).natAbs^2 ≤ 4*c ∧
      (P^2-4*Q).natAbs*(U P Q n).natAbs^2 ≤ 4*c ∧
      (¬NewPrime P Q n ↔ radical (a*b*c) ^ 2 ∣
        (2*(V P Q n).natAbs*Q.natAbs*(P^2-4*Q).natAbs)^2 *
          (old P Q n (factors n)*(U P Q n).natAbs)) := by
  have pos : 0<n := by omega
  have u := hp.2.2.2.2 n pos
  have up := Int.natAbs_pos.mpr u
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
  have small : ((V P Q n).natAbs^2).gcd (4*Q.natAbs^n) ∣ 4 :=
    ((cp'.pow_left 2).coprime_dvd_left
      (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)
  obtain ⟨a,b,c,pa,pb,s,co,dv,l,h,d⟩ :=
    reduceZ (by positivity) (by positivity) (by positivity) small tri
  have pc : 0<c := by omega
  exact ⟨a,b,c,pa,pb,s,co,l,h,exactABC hp hn (by positivity) dv
    (dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) _) d)⟩
#print axioms exactTriple
end Granville.RationalTriple
