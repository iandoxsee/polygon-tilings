import FirstPrimes.TraceUnits

/-! The unconditional Jacobi-symbol comparison implies the unrestricted
result. No square or failure hypothesis occurs in Comparison. -/
namespace FirstPrimes.JacobiReduction
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.RankFactors FirstPrimes.AllSigns
open FirstPrimes.TraceUnits FirstPrimes.SignAudit FirstPrimes.Assembly

def Comparison : Prop :=
  ∀ P C : ℤ, Admissible P C → ∀ a m : ℕ, 3<m → Odd m → Identity m (part P C (2^a*m))

variable {A m q d b : ℕ} {t x u : ℤ}

theorem neg (r : ZMod 2) : sign r = -1 ↔ r=1 := by
  revert r;decide

theorem positive (r : ZMod 2) : sign r = 1 ↔ r=0 := by
  revert r;decide

theorem cancel_square (z : ℤ) (p y : ℕ) (hp : 0<p) (hy : 0<y) (r : ZMod 2)
    (e : jacobiSym z (p*y^2) = sign r) : jacobiSym z p = sign r := by
  rw [jacobiSym.mul_right' _ hp.ne' (pow_ne_zero _ hy.ne'),jacobiSym.pow_right] at e
  rcases jacobiSym.trichotomy z y with a|a|a
  · rw [a,zero_pow (by decide : 2≠0),mul_zero] at e
    unfold sign at e;split at e <;> contradiction
  · simpa [a] using e
  · simpa [a] using e

theorem square (h : Identity m A) (ha : 0<A) (y : ℕ) (sq : A=y^2)
    [Fact q.Prime] (d : ℕ) : SignLaw m d q 0 := by
  obtain ⟨t,both,_,test⟩ := h
  intro x u ox nx ou cu
  have hy : 0<y := by by_contra! k;rw [sq,show y=0 by omega] at ha;contradiction
  have t1 := test x u ox nx ou cu
  rw [sq,← one_mul (y^2)] at t1
  have s := cancel_square _ _ _ (by decide) hy _ t1
  rw [jacobiSym.one_right] at s
  rw [(positive _).mp s.symm];simp

open scoped Classical in
theorem residue [Fact q.Prime] {both : Bool}
    (rt : V t (-1) d ≡ 2 [ZMOD (q:ℤ)]) (dx : (d:ℤ) ∣ x) (ou : Odd u)
    {r : ZMod 2} (eq : jacobiSym (eval t m both x u) q = sign r) :
    r = if ¬IsSquare (u:ZMod q) then (if both then 0 else 1) else 0 := by
  classical
  have e := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (at_multiple rt dx ou)
  have e' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (at_multiple rt
    (dvd_mul_of_dvd_left dx (↑((m+1)/2):ℤ)) ou)
  have r1 : r=1 ↔ ¬IsSquare (↑(eval t m both x u):ZMod q) := by
    rw [← neg,← eq,ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
  cases both
  · simp [eval,e] at r1
    split
    next n => exact r1.mpr n
    next n => exact (by decide : ∀ a : ZMod 2, a ≠ 1 → a=0) _ (mt r1.mp n)
  · have z : IsSquare (↑(eval t m true x u):ZMod q) := by
      refine ⟨(u:ZMod q),?_⟩
      simp only [eval,if_true,Int.cast_mul,e,e']
    simpa using (show r=0 from (by decide : ∀ a : ZMod 2, a ≠ 1 → a=0) _
      (fun l => (r1.mp l) z))

theorem extra [Fact q.Prime] (h : Identity m A) (ha : 0<A) (y : ℕ) (sq : A=q*y^2)
    (o : Odd m) (eq : m=d*q^b) (nd : ¬q ∣ d) (top : Top m q)
    (pm : d ∣ q-1 ∨ d ∣ q+1) : ∃ e, SignLaw m d q e := by
  have pr : q.Prime := Fact.out
  obtain ⟨t,both,rt,test⟩ := h
  have hy : 0<y := by by_contra! k;rw [sq,show y=0 by omega] at ha;simp at ha
  have dv : q ∣ A := sq.symm ▸ dvd_mul_right _ _
  have root : V t (-1) d ≡ 2 [ZMOD (q:ℤ)] := by
    have z := rt.of_dvd (Int.natCast_dvd_natCast.mpr dv)
    rw [eq,mul_comm d] at z
    exact (iterate _ _ _).symm.trans z
  have calcq (x u : ℤ) (ox : Odd x) (nx : ¬(m:ℤ) ∣ x) (ou : Odd u) (cu : u.natAbs.Coprime m) :
      jacobiSym (eval t m both x u) q = sign (interval m (x*u) + interval m x) := by
    have z := test x u ox nx ou cu
    rw [sq] at z
    exact cancel_square _ _ _ pr.pos hy _ z
  refine ⟨if both then 0 else 1,?_⟩
  intro x u ox nx ou cu
  by_cases dx : (d:ℤ) ∣ x
  · simpa only [dx,true_and] using residue root dx ou (calcq x u ox nx ou cu)
  rw [if_neg (fun t => dx t.1)]
  have dm : d ∣ m := ⟨_,eq⟩
  have od := Odd.of_dvd_nat o dm
  have hd : 1<d := by
    have od' := Nat.odd_iff.mp od
    by_contra! w
    simp [show d=1 by omega] at dx
  have big : 3<q := by
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hd.ne'
    have l := lower o hp (pd.trans dm)
    have lim := top.2 _ hp (pd.trans dm)
    have ne : p ≠ q := by rintro rfl;exact nd pd
    omega
  have oq : Odd (q:ℤ) := by exact_mod_cast pr.eq_two_or_odd'.resolve_left (by omega)
  have n : ¬(m:ℤ) ∣ (q:ℤ)^b*x := by
    rw [eq,Nat.cast_mul,Nat.cast_pow,mul_comm (d:ℤ)]
    exact fun r => dx ((mul_dvd_mul_iff_left (by positivity : (q:ℤ)^b ≠ 0)).mp r)
  have z := calcq _ _ (oq.pow.mul ox) n ou cu
  rw [jacobiSym.mod_left' (same (q:=q) b m both t x u),calcq _ _ ox nx ou cu] at z
  apply (positive _).mp
  rw [z]
  have hb : b≠0 := by
    intro h0
    rw [h0,pow_zero,mul_one] at eq
    exact nd (eq ▸ top.1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  rw [eq,Window.vanish hd od pr big nd pm k ou dx (cu.coprime_dvd_right dm)]
  rfl

theorem sign_input (h : Comparison) : SignInput := by
  intro P C a k m big o q inst top d b eq nd sq
  have idn := h P C a k m big o
  have pos := part_pos P C (2^k*m)
  obtain ⟨y,sy|sy⟩ := sq
  · exact ⟨0,square idn pos y sy d,fun he => (zero_ne_one he).elim⟩
  have dn : d ∣ 2^k*m := dvd_mul_of_dvd_right (show d ∣ m from ⟨_,eq⟩) _
  have div := Nat.dvd_ordCompl_of_dvd_not_dvd dn nd
  have hn := Nat.le_mul_of_pos_left m (by positivity : 0<2^k)
  have dv : (q:ℤ) ∣ RankFactors.A P C (2^k*m) := Int.natCast_dvd_natCast.mpr
    (sy.symm ▸ dvd_mul_right _ _)
  have pm := (CycloOrder.order_test (p:=q) (factors a) (by omega : 1<2^k*m)
    (CycloOrder.positive a.pos a.disc (by omega : 0<2^k*m)).ne' a.cop dv).2
  obtain ⟨e,law⟩ := extra idn pos y sy o eq nd top (pm.imp (dvd_trans div) (dvd_trans div))
  exact ⟨e,law,fun _ => ⟨y,sy⟩⟩

theorem target (h : Comparison) : Target := Assembly.target (sign_input h)

end FirstPrimes.JacobiReduction
