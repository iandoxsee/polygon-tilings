import Margin29

noncomputable section
namespace Granville.Cofactor29
open LayerPrimitive LucasContact ExceptionAudit LucasTwist RationalTriple
open Audit27 Audit28
open OAI.NumberTheory.ABC

def fixedPart (P Q : ℤ) (n : ℕ) := basis P Q n * old P Q n (factors n)
def correction (P Q : ℤ) (n : ℕ) := Nat.gcd n (last P Q n)
def support (P Q : ℤ) (n : ℕ) := radical (payload P Q n)
def repeats (P Q : ℤ) (n : ℕ) := fixedPart P Q n / radical (fixedPart P Q n)

variable {P Q : ℤ} {n a b c p : ℕ}

private theorem mixed {x y z : ℕ} (hg : x.gcd y ∣ 4) (sum : x+y=z ∨ x+z=y ∨ y+z=x)
    (kind : matchesLucas x y z a b c) :
    ∃ g, g ∣ 4 ∧ g^3*(a*b*c)=x*y*z := by
  let g := x.gcd y
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dy : g ∣ y := Nat.gcd_dvd_right _ _
  have dz : g ∣ z := by
    rcases sum with e|e|e
    · exact e ▸ dvd_add dx dy
    · rw [← e] at dy
      exact (Nat.dvd_add_right dx).mp dy
    · rw [← e] at dx
      exact (Nat.dvd_add_right dy).mp dx
  refine ⟨g,hg,?_⟩
  have prod : a*b*c = (x/g)*(y/g)*(z/g) := by
    change places (x/g) (y/g) (z/g) a b c at kind
    rcases kind with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring
  rw [prod]
  calc
    _ = (g*(x/g))*(g*(y/g))*(g*(z/g)) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' dx,Nat.mul_div_cancel' dy,Nat.mul_div_cancel' dz]

set_option maxHeartbeats 900000 in
private theorem rawSupport (hp : Admissible P Q) (pos : 0<n)
    (s : a+b=c) (kind : fromLucas P Q n a b c) (pr : Nat.Prime p) :
    p ∣ a*b*c ↔ p ∣ basis P Q n ∨ p ∣ (U P Q n).natAbs := by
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
  have hg : ((V P Q n).natAbs^2).gcd (4*Q.natAbs^n) ∣ 4 :=
    ((cp'.pow_left 2).coprime_dvd_left
      (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)
  obtain ⟨g,dg,e⟩ := mixed hg tri kind
  have pow (v k : ℕ) (pos : 0<k) : p ∣ v^k ↔ p ∣ v :=
    ⟨pr.dvd_of_dvd_pow,fun d => d.trans (dvd_pow_self v pos.ne')⟩
  have ch (v : ℕ) : p ∣ traceCharge v ↔ p ∣ 2 ∨ p ∣ v := by
    unfold traceCharge
    split
    · next h => exact ⟨Or.inr,fun t => t.elim (fun d => d.trans h) id⟩
    · exact pr.dvd_mul
  have four : p ∣ 4 ↔ p ∣ 2 := pow 2 2 (by decide)
  have gt : p ∣ g → p ∣ 2 := fun d => four.mp (d.trans dg)
  have two : p ∣ 2 → p ∣ a*b*c := by
    intro d
    apply d.trans
    by_cases ha : 2 ∣ a
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _
    by_cases hb : 2 ∣ b
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ c) _
  have rhs : p ∣ (V P Q n).natAbs^2 * (4*Q.natAbs^n) *
      ((P^2-4*Q).natAbs*(U P Q n).natAbs^2) ↔ p ∣ basis P Q n ∨ p ∣ (U P Q n).natAbs := by
    simp only [basis,pr.dvd_mul,ch,four,pow _ 2 (by decide),pow _ n pos,
      or_assoc,or_left_comm,or_comm]
  rw [← rhs,← e]
  exact ⟨fun d => dvd_mul_of_dvd_right d _, fun t => (pr.dvd_mul.mp t).elim (fun d => two (gt (pr.dvd_of_dvd_pow d))) id⟩

private theorem outside (hp : Admissible P Q) (hn : 12<n)
    (pr : Nat.Prime p) (hit : p ∣ (U P Q n).natAbs) :
    p ∣ payload P Q n ↔ ¬ p ∣ fixedPart P Q n := by
  have pos : 0<n := by omega
  have nz := hp.2.2.2.2 n pos
  obtain ⟨A,C,la,eq⟩ := actual P Q pos nz
  have r := Nat.prime_def.mp pr
  have h := cast_dvd.mp hit
  constructor
  · intro fresh
    have ht : p ∣ clean n A.natAbs := by rw [eq];exact fresh
    have off := clean_off hp hn la r ht
    have hl : p ∣ A.natAbs := dvd_trans ht ⟨_,(Audit27.split n _).trans (mul_comm _ _)⟩
    have free := LucasSquareClass.off_cuts (admissibleCp hp) pos nz la r hl off
    obtain ⟨un,first⟩ := (avoid pos r h (factors_complete pos)).mp free
    have oo := (old_dvd (P := P) (Q := Q) (fun q hq => ((factors_complete pos q).mp hq).2)).2
    have p2 : ¬p ∣ 2 := by
      have g := (prime_profile hp hn r fresh).2.2
      intro d
      have l := Nat.le_of_dvd (by decide) d
      have := pr.two_le
      rcases g with g|g <;> exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) g
    have p4 : ¬p ∣ 4 := fun d => p2 (pr.dvd_of_dvd_pow (show p ∣ 2^2 from d))
    have pq : ¬p ∣ Q.natAbs := by
      intro d
      apply LayerPrimitive.adj r un n h
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [recU]
      exact Int.dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left (cast_dvd.mp d) _)
    have pv : ¬p ∣ (V P Q n).natAbs := by
      intro hv
      have eq := (powerPair hp pos).2.2
      have hh : (p:ℤ) ∣ (P^2-4*Q) * U P Q n ^ 2 :=
        dvd_mul_of_dvd_right (dvd_trans h (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))) _
      rw [← eq] at hh
      have hh' : (p:ℤ) ∣ 4*Q^n := by
        have hv' := dvd_trans (cast_dvd.mp hv) (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
        simpa using dvd_sub hv' hh
      rw [← cast_dvd,Int.natAbs_mul,Int.natAbs_pow] at hh'
      exact pq (pr.dvd_of_dvd_pow ((pr.dvd_mul.mp hh').resolve_left p4))
    have tc : ¬p ∣ traceCharge (V P Q n).natAbs := by
      unfold traceCharge
      split
      · exact pv
      · exact fun d => (pr.dvd_mul.mp d).elim p2 pv
    have no := mt cast_dvd.mp un
    have o : ¬p ∣ old P Q n (factors n) := fun d => free (dvd_trans d oo)
    simp only [fixedPart,basis,pr.dvd_mul,tc,pq,no,o,or_self,not_false_eq_true]
  · intro fb
    have o : ¬p ∣ old P Q n (factors n) := fun d => fb (dvd_mul_of_dvd_right d _)
    have un : ¬(p:ℤ) ∣ P^2-4*Q := fun d => fb (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (cast_dvd.mpr d) _) _)
    have first := (maximal pos r un h).mpr (fun q hq qn hq' => o
      (dvd_trans (cast_dvd.mpr hq') (mem_old ((factors_complete pos q).mpr ⟨hq,qn⟩))))
    have off := (to_layer pos la r un first h).1
    have full : p ∣ last P Q n := (pr.dvd_mul.mp
      (show p ∣ last P Q n * old P Q n (factors n) by rw [old_last pos];exact hit)).resolve_right o
    rw [Audit27.split n (last P Q n)] at full
    exact (pr.dvd_mul.mp full).resolve_left (fun d => off (dvd_trans d (Nat.gcd_dvd_left _ _)))

private theorem positive (hp : Admissible P Q) (hn : 0<n) :
    0 < fixedPart P Q n ∧ 0 < payload P Q n ∧ 0 < correction P Q n := by
  have h := massPos hp hn
  have e : mass P Q n = (fixedPart P Q n)^2 * (correction P Q n * payload P Q n) := by
    unfold fixedPart correction payload mass
    rw [← Audit27.split,← old_last hn]
    ring
  rw [e] at h
  exact ⟨Nat.pos_of_ne_zero (by intro z; simp [z] at h),
    Nat.pos_of_ne_zero (by intro z; simp [z] at h),Nat.pos_of_ne_zero (by intro z; simp [z] at h)⟩

theorem radicalSplit (hp : Admissible P Q) (hn : 12<n) (pa : 0<a) (pb : 0<b)
    (s : a+b=c) (kind : fromLucas P Q n a b c) :
    radical (a*b*c) = radical (fixedPart P Q n) * support P Q n := by
  have pos : 0<n := by omega
  obtain ⟨fp,lp,_⟩ := positive hp pos
  have cp : 0<c := by omega
  have zp : 0<a*b*c := by positivity
  have l := payload_div (P:=P) (Q:=Q) pos
  have d := (old_dvd (P:=P) (Q:=Q) (fun q hq => ((factors_complete pos q).mp hq).2)).1
  have dis : Disjoint (fixedPart P Q n).primeFactors (payload P Q n).primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p x y
    obtain ⟨pr,hit,_⟩ := Nat.mem_primeFactors.mp y
    exact (outside hp hn pr (hit.trans l)).mp hit (Nat.mem_primeFactors.mp x).2.1
  have eq : (a*b*c).primeFactors =
      (fixedPart P Q n).primeFactors ∪ (payload P Q n).primeFactors := by
    ext p
    have mem (x : ℕ) (xp : 0<x) : p ∈ x.primeFactors ↔ Nat.Prime p ∧ p ∣ x :=
      Nat.mem_primeFactors.trans ⟨fun ⟨r,d,_⟩ => ⟨r,d⟩,fun ⟨r,d⟩ => ⟨r,d,xp.ne'⟩⟩
    rw [Finset.mem_union,mem _ zp,mem _ fp,mem _ lp]
    by_cases pr : Nat.Prime p
    · rw [rawSupport hp pos s kind pr]
      have hh : p ∣ payload P Q n ↔ p ∣ (U P Q n).natAbs ∧ ¬p ∣ fixedPart P Q n :=
        ⟨fun x => ⟨x.trans l,(outside hp hn pr (x.trans l)).mp x⟩,
          fun x => (outside hp hn pr x.1).mpr x.2⟩
      have ee : p ∣ fixedPart P Q n ↔ p ∣ basis P Q n ∨ p ∣ old P Q n (factors n) :=
        pr.dvd_mul
      have h : p ∣ old P Q n (factors n) → p ∣ (U P Q n).natAbs := fun x => x.trans d
      rw [hh,ee]
      simp only [pr,true_and]
      constructor
      · rintro (x|x)
        · exact .inl (.inl x)
        by_cases y : p ∣ basis P Q n ∨ p ∣ old P Q n (factors n)
        · exact .inl y
        · exact .inr ⟨x,y⟩
      · rintro ((x|x)|⟨x,_⟩)
        · exact .inl x
        · exact .inr (h x)
        · exact .inr x
    · simp [pr]
  unfold support radical
  rw [eq,Finset.prod_union dis]

theorem primitiveSquare (hp : Admissible P Q) (hn : 12<n) :
    ¬HasWitness P Q n ↔ ∃ t : ℕ, 0<t ∧ payload P Q n = (support P Q n*t)^2 := by
  have cert := clean_iff hp hn
  have lp := (positive hp (by omega : 0<n)).2.1
  constructor
  · intro bad
    obtain ⟨y,e⟩ : Square (payload P Q n) := by by_contra no; exact bad (cert.mpr no)
    rw [← sq] at e
    have yp : 0<y := by by_contra! z; rw [e,Nat.eq_zero_of_le_zero z] at lp; simp at lp
    have sub : (payload P Q n).primeFactors ⊆ y.primeFactors := by
      intro p h
      obtain ⟨pr,hit,_⟩ := Nat.mem_primeFactors.mp h
      rw [e] at hit
      exact Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_of_dvd_pow hit,yp.ne'⟩
    have d : support P Q n ∣ y :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub) (Nat.prod_primeFactors_dvd y)
    obtain ⟨t,rfl⟩ := d
    exact ⟨t,Nat.pos_of_mul_pos_left yp,e⟩
  · rintro ⟨t,_,e⟩ h
    exact cert.mp h ⟨_,e.trans (sq _)⟩

theorem cofactorSplit (hp : Admissible P Q) (hn : 12<n) (pa : 0<a) (pb : 0<b)
    (s : a+b=c) (kind : fromLucas P Q n a b c)
    {t : ℕ} (e : payload P Q n = (support P Q n*t)^2) :
    residual P Q n a b c (correction P Q n * (repeats P Q n*t)^2) := by
  have pos : 0<n := by omega
  have d : radical (fixedPart P Q n) * repeats P Q n = fixedPart P Q n :=
    Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd _)
  have m : mass P Q n = (fixedPart P Q n)^2 * (correction P Q n * payload P Q n) := by
    unfold fixedPart correction payload mass
    rw [← Audit27.split,← old_last pos]
    ring
  unfold residual
  rw [m,radicalSplit hp hn pa pb s kind,e]
  conv_lhs => lhs; lhs; rw [← d]
  ring

#print axioms radicalSplit
#print axioms primitiveSquare
#print axioms cofactorSplit

open Real
/-- The same triple and integer t retain the full primitive part and both gaps. -/
theorem layerGap (hp : Admissible P Q) (hn : 30<n) (fail : ¬HasWitness P Q n)
    (wide : 10000 ≤ n ∨ 2 * exp 7 ≤ P.natAbs ∨ exp 7 ^ 2 ≤ Q.natAbs) :
    ∃ a b c t : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧ fromLucas P Q n a b c ∧
      0<t ∧ payload P Q n = (support P Q n*t)^2 ∧
      residual P Q n a b c (correction P Q n*(repeats P Q n*t)^2) ∧
      let G := log c - log (radical (a*b*c)) - log (correction P Q n)/2 -
        log (repeats P Q n) - log t
      24*(n:ℝ)*G ≥ n.totient*log c ∧ 24*G ≥ n.totient*log 2 := by
  obtain ⟨a,b,c,J,pa,pb,s,co,kind,e,_,g⟩ := joint hp hn fail wide
  obtain ⟨t,tp,h⟩ := (primitiveSquare hp (by omega)).mp fail
  have x := cofactorSplit hp (by omega) pa pb s kind h
  refine ⟨a,b,c,t,pa,pb,s,co,kind,tp,h,x,?_⟩
  have p := residualPos hp (by omega) x
  unfold residual at e x
  have eq := Nat.mul_left_cancel (pow_pos p.1 2) (e.symm.trans x)
  have d := p.2
  have up : 0<repeats P Q n := Nat.pos_of_ne_zero (by intro z; simp [z] at d)
  have cp : 0<correction P Q n := Nat.pos_of_mul_pos_right d
  have ident : log c - log (radical (a*b*c)) - log J/2 =
      log c - log (radical (a*b*c)) - log (correction P Q n)/2 -
        log (repeats P Q n) - log t := by
    rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,log_mul (by positivity) (by positivity),
      log_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity)]
    ring
  rw [ident] at g
  exact g
#print axioms layerGap
end Granville.Cofactor29
