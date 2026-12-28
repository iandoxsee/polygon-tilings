import FirstPrimes.QuarterObstruction

/-! A period whose powers include ±3 would force the forbidden sixth-interval law. -/
namespace FirstPrimes.QuarterTransport
open FirstPrimes.TransferBits FirstPrimes.ResidueMoves FirstPrimes.VanishingBridge
open FirstPrimes.Adjacent FirstPrimes.LeafParity FirstPrimes.ReducedOrder
open FirstPrimes.QuarterObstruction FirstPrimes.QuarterLaw FirstPrimes.UnitOrbit
open Finset
variable {k : ℕ} {ps : List ℕ} {x u t : ℤ}

def Period (k : ℕ) (t : ℤ) : Prop :=
  ∀ x u : ℤ, Odd x → ¬(k:ℤ) ∣ x → Odd u → u.natAbs.Coprime k →
    upper k (u*(t*x)) + upper k (t*x) = upper k (u*x) + upper k x

noncomputable def changeAt (k : ℕ) (ps : List ℕ) (u x : ℤ) :=
  extendJ k ps (u*x) 1 + extendJ k ps x 1

theorem scale (l : Level k ps) (full : FloorBoundary.Full k ps)
    (ot : Odd t) (ct : t.natAbs.Coprime k) (period : Period k t)
    (ou : Odd u) (cu : u.natAbs.Coprime k) (nx : ¬ (k:ℤ) ∣ x) :
    changeAt k ps u (t*x) = changeAt k ps u x := by
  obtain ⟨ob,nb,_,h⟩ := shifted l full u x ou cu nx
  let b := 2*x+k
  have nt : ¬(k:ℤ) ∣ t*b := by rw [mul_comm];exact SineUnit.nondiv nb ct
  have e : t*b ≡ 2*(t*x) [ZMOD (k:ℤ)] := by
    rw [Int.modEq_iff_dvd];exact ⟨-t,by unfold b;ring⟩
  have d := pair l full u (t*b) ou cu (ot.mul ob) nt
  have aux (a : ℤ) : extendJ k ps (2*a) 2 = extendJ k ps a 1 := by
    simpa using scaling l (Nat.coprime_two_left.mpr l.odd) a 1
  rw [respect l (e.mul_left u) (Int.ModEq.refl _),respect l e (Int.ModEq.refl _),
    mul_left_comm u,aux,aux] at d
  exact d.trans ((period b u ob nb ou cu).trans h.symm)

theorem iterate (l : Level k ps) (full : FloorBoundary.Full k ps)
    (ot : Odd t) (ct : t.natAbs.Coprime k) (period : Period k t)
    (ou : Odd u) (cu : u.natAbs.Coprime k) (nx : ¬ (k:ℤ) ∣ x) (n : ℕ) :
    changeAt k ps u (t^n*x) = changeAt k ps u x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (scale l full ot ct period ou cu (by
      rw [mul_comm];exact SineUnit.nondiv nx (by rw [Int.natAbs_pow];exact ct.pow_left n))).trans ih

theorem boundary_eq (l : Level k ps) (no : ¬3 ∣ k) (hx : x%3 ≠ 0) :
    boundary k ps x = extendJ k ps x 1 + extendJ k ps x 3 := by
  have xm : (x : ZMod 3) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero];exact hx
  rw [extendJ,extendJ,if_pos (one k x),if_pos (three k xm)]
  have a := fits l (leaf l.odd (one k x)) (slope k x.natAbs) (by simp)
  have b := fits l (leaf l.odd (three k xm)) (slope k x.natAbs) (by
    intro p hp
    rw [mul_comm x (3:ℤ),Int.natAbs_mul,show (3:ℤ).natAbs = 3 by rfl]
    exact (same_three l.pos (Or.inl no) p (l.hp p hp).1).symm)
  exact (MobiusParity.cancel a b l.len').symm

theorem transport (l : Level k ps) (full : FloorBoundary.Full k ps) (no : ¬3 ∣ k)
    (ot : Odd t) (ct : t.natAbs.Coprime k) (period : Period k t)
    (n : ℕ) (p : t^n ≡ 3 [ZMOD (k:ℤ)] ∨ t^n ≡ -3 [ZMOD (k:ℤ)]) :
    Invariant k := by
  intro x ox hx nx u hu
  obtain ⟨oxu,hxu⟩ := good hu ox hx
  have cu : (u:ℤ).natAbs.Coprime k := by simpa using (Nat.coprime_mul_iff_right.mp hu).2
  have ou : Odd (u:ℤ) := by
    exact_mod_cast Nat.coprime_two_right.mp
      ((Nat.coprime_mul_iff_right.mp hu).1.coprime_dvd_right (by decide : 2 ∣ 6))
  obtain ⟨v,cv,hv⟩ := QuarterOrbit.invert l (y:=3) (Nat.prime_three.coprime_iff_not_dvd.mpr no)
  have nv : ¬ (k:ℤ) ∣ (v:ℤ)*x := by rw [mul_comm];exact SineUnit.nondiv nx (by simpa)
  have e := iterate l full ot ct period ou cu nv n
  have aux (z : ℤ) : extendJ k ps (t^n*((v:ℤ)*z)) 1 = extendJ k ps z 1 := by
    have a : extendJ k ps ((v:ℤ)*(3*z)) 1 = extendJ k ps z 1 := by
      rw [← hv];simpa using scaling l (Nat.prime_three.coprime_iff_not_dvd.mpr no) z 1
    rcases p with p|p
    · rw [respect l (p.mul_right _) (Int.ModEq.refl _),mul_left_comm (3:ℤ),a]
    · rw [respect l (p.mul_right _) (Int.ModEq.refl _),neg_mul,(FourTerm.laws l).neg,
        mul_left_comm (3:ℤ),a]
  unfold changeAt at e
  rw [mul_left_comm (u:ℤ) (t^n),mul_left_comm (u:ℤ) (v:ℤ),aux,aux,← hv,← hv,mul_comm (u:ℤ)] at e
  have f := FloorBoundary.formula l full hxu oxu (SineUnit.nondiv nx cu)
  have g := FloorBoundary.formula l full hx ox nx
  rw [boundary_eq l no hxu] at f
  rw [boundary_eq l no hx] at g
  exact (by decide : ∀ a b c d i j z : Bit,
    a+c=b+d → a+b=i+z → c+d=j+z → i=j) _ _ _ _ _ _ _ e f g

open FirstPrimes.SignAudit FirstPrimes.FloorBoundary
variable {m d q : ℕ} [Fact q.Prime]

/-- The arithmetic obstruction for a single missing prime. The conclusion also
applies to composite or negative multipliers with the same power condition. -/
theorem no_period (o : Odd m) (no : ¬3 ∣ m) (eq : m=d*q)
    (big : 1<d) (hq : 7≤q) (sf : ∀ p : ℕ, p.Prime → ¬ p*p ∣ m)
    (ot : Odd t) (ct : t.natAbs.Coprime m)
    (n : ℕ) (p : t^n ≡ 3 [ZMOD (m:ℤ)] ∨ t^n ≡ -3 [ZMOD (m:ℤ)]) :
    ¬ Period m t := by
  have hp : q.Prime := Fact.out
  have hm : 0<m := eq ▸ mul_pos (by omega : 0<d) hp.pos
  have co : d.Coprime q := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    intro div
    exact sf q hp (by rw [eq];exact mul_dvd_mul_right div q)
  obtain ⟨a,pa,da⟩ := Nat.exists_prime_and_dvd big.ne'
  have size : 2 ≤ m.primeFactors.card := two_primes hm pa hp
    (by rw [eq];exact dvd_mul_of_dvd_left da _) (by rw [eq];exact dvd_mul_left _ _)
    (by intro h;subst a;exact hp.coprime_iff_not_dvd.mp co.symm da)
  have l := level hm o size
  have up : Level (3*m) (3::m.primeFactors.toList) := by
    refine ⟨by omega,Odd.mul (by decide) o,?_,?_,?_,?_⟩
    · rw [List.prod_cons];exact mul_dvd_mul_left _ l.dvd
    · intro p h
      rcases List.mem_cons.mp h with rfl|t
      · exact ⟨by decide,by decide⟩
      · exact l.hp p t
    · rw [List.nodup_cons]
      exact ⟨fun h => no (Nat.mem_primeFactors.mp (mem_toList.mp h)).2.1,l.nd⟩
    · rw [List.length_cons];have := l.len;omega
  have cv : Covers (3*m) (3::m.primeFactors.toList) := by
    intro p pr dv ne
    have c := pr.coprime_iff_not_dvd.mpr (show ¬p ∣ 3 by
      intro h;exact ne ((Nat.dvd_prime Nat.prime_three).mp h |>.resolve_left pr.ne_one))
    exact ⟨List.mem_cons.mpr (Or.inr (full hm p pr (c.dvd_of_dvd_mul_left dv))),
      fun h => sf p pr ((c.mul_left c).dvd_of_dvd_mul_left h)⟩
  exact fun h => NoReducedSigns.adjoined l up no (full hm) cv eq co big hq
    (Or.inl (transport l (full hm) no ot ct h n p))

end FirstPrimes.QuarterTransport
