import FirstPrimes.QuarterOrbit

namespace FirstPrimes.QuarterObstruction
open FirstPrimes.QuarterLaw FirstPrimes.QuarterFloor FirstPrimes.QuarterOrbit
open FirstPrimes.TransferBits FirstPrimes.ResidueMoves FirstPrimes.VanishingBridge
open FirstPrimes.Adjacent FirstPrimes.LatticeBridge Finset

variable {k : ℕ} {ps : List ℕ}

theorem identify (hk : 0 < k) (x : ℤ) : upper k x = J k x := by
  unfold upper J indices window places
  rw [Int.cast_sum,show (range k).filter (fun i => k.Coprime i ∧ k<4*i ∧ 2*i<k) =
      ((range k).filter (fun j => k.Coprime j ∧ 2*j<k)).filter (fun j => k<4*j) by
        ext j;simp;tauto, sum_filter (fun j : ℕ => k<4*j)]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp only [one_mul,zero_mul]
  unfold DropThree.term
  apply congrArg (Int.cast (R:=Bit))
  symm
  have hi : (0:ℤ) < k := by exact_mod_cast hk
  have hr : (0:ℚ) < k := by exact_mod_cast hk
  rw [Int.floor_eq_iff,← mul_div_assoc,le_div_iff₀ hr,div_lt_iff₀ hr]
  constructor
  · exact_mod_cast Int.ediv_mul_le (x*j) hi.ne'
  · exact_mod_cast Int.lt_ediv_add_one_mul_self (x*j) hi

def Flat (k : ℕ) := ∀ u : ℤ, Odd u → u.natAbs.Coprime k →
    ∀ a b : ℤ, Odd a → Odd b → ¬(k:ℤ) ∣ a → ¬(k:ℤ) ∣ b →
    a.natAbs.gcd k = b.natAbs.gcd k →
    upper k (u*a) + upper k a = upper k (u*b) + upper k b

theorem pair (l : Level k ps) (full : FloorBoundary.Full k ps)
    (u a : ℤ) (ou : Odd u) (cu : u.natAbs.Coprime k) (oa : Odd a) (na : ¬(k:ℤ) ∣ a) :
    extendJ k ps (u*a) 2 + extendJ k ps a 2 = upper k (u*a) + upper k a := by
  have dn : ¬(k:ℤ) ∣ u*a := by
    rw [mul_comm];exact SineUnit.nondiv na cu
  rw [identify l.pos,identify l.pos]
  exact delta_bit l full (ou.mul oa) oa dn na (by rw [Int.natAbs_mul,cu.gcd_mul_left_cancel])

theorem lift_odd (o : Odd k) (u : ℤ) :
    ∃ v : ℤ, Odd v ∧ v ≡ u [ZMOD (k:ℤ)] := by
  by_cases h : Odd u
  · exact ⟨u,h,Int.ModEq.refl _⟩
  rw [Int.odd_iff] at h
  rw [Nat.odd_iff] at o
  exact ⟨u+k,Int.odd_iff.mpr (by omega),Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩⟩

theorem shifted (l : Level k ps) (full : FloorBoundary.Full k ps)
    (u a : ℤ) (ou : Odd u) (cu : u.natAbs.Coprime k) (na : ¬(k:ℤ) ∣ a) :
    let b := 2*a+k
    Odd b ∧ ¬(k:ℤ) ∣ b ∧ b.natAbs.gcd k = a.natAbs.gcd k ∧
    extendJ k ps (u*a) 1 + extendJ k ps a 1 = upper k (u*b) + upper k b := by
  intro b
  have ob : Odd b := by
    have := Nat.odd_iff.mp l.odd
    unfold b;rw [Int.odd_iff];omega
  have t : b ≡ 2*a [ZMOD (k:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-1,by unfold b;ring⟩
  have e := Nat.coprime_two_left.mpr l.odd
  have nb : ¬ (k:ℤ) ∣ b := fun h => na (Int.natCast_dvd.mpr
    (e.symm.dvd_of_dvd_mul_left (by
      have h' := Int.natCast_dvd.mp ((div_iff (dvd_refl k) t).mp h)
      rwa [Int.natAbs_mul] at h')))
  refine ⟨ob,nb,by rw [gcd_eq t,Int.natAbs_mul,show (2:ℤ).natAbs=2 by rfl,e.gcd_mul_left_cancel],?_⟩
  have aux (x : ℤ) : extendJ k ps (2*x) 2 = extendJ k ps x 1 := by
    simpa using scaling l e x 1
  rw [← pair l full u b ou cu ob nb,respect l (t.mul_left u) (Int.ModEq.refl _),
    respect l t (Int.ModEq.refl _),mul_left_comm u,aux,aux]

theorem impossible (hk : 0 < k) (o : Odd k) (sf : Squarefree k)
    (size : 2 ≤ k.primeFactors.card) : ¬ Flat k := by
  let l := SignAudit.level hk o size
  have full := SignAudit.full hk
  intro s
  apply obstruction l full sf
  intro u cu a b ab
  obtain ⟨v,ov,t⟩ := lift_odd o u
  have cv : v.natAbs.Coprime k := (gcd_eq t).trans cu
  rw [← respect l (t.mul_right a) (Int.ModEq.refl _),← respect l (t.mul_right b) (Int.ModEq.refl _)]
  by_cases na : (k:ℤ) ∣ a
  · have nb : (k:ℤ) ∣ b := Int.natCast_dvd.mpr (dvd_trans
      (ab ▸ Nat.dvd_gcd (Int.natCast_dvd.mp na) (dvd_refl k) : k ∣ b.natAbs.gcd k)
      (Nat.gcd_dvd_left _ _))
    have e : a ≡ b [ZMOD (k:ℤ)] := Int.modEq_iff_dvd.mpr (dvd_sub nb na)
    rw [respect l (e.mul_left v) (Int.ModEq.refl _),respect l e (Int.ModEq.refl _)]
  have nb : ¬ (k:ℤ) ∣ b := fun d => na (Int.natCast_dvd.mpr (dvd_trans
    (ab.symm ▸ Nat.dvd_gcd (Int.natCast_dvd.mp d) (dvd_refl k) : k ∣ a.natAbs.gcd k)
    (Nat.gcd_dvd_left _ _)))
  obtain ⟨oa,qa,ga,ea⟩ := shifted l full v a ov cv na
  obtain ⟨ob,qb,gb,eb⟩ := shifted l full v b ov cv nb
  rw [ea,eb]
  exact s v ov cv _ _ oa ob qa qb (ga.trans (ab.trans gb.symm))

/-- A witness form that has no list, auxiliary level or character. -/
theorem witness (hk : 0 < k) (o : Odd k) (sf : Squarefree k)
    (size : 2 ≤ k.primeFactors.card) :
    ∃ u a b : ℤ, Odd u ∧ u.natAbs.Coprime k ∧ Odd a ∧ Odd b ∧
      ¬ (k:ℤ) ∣ a ∧ ¬ (k:ℤ) ∣ b ∧ a.natAbs.gcd k = b.natAbs.gcd k ∧
      upper k (u*a) + upper k a ≠ upper k (u*b) + upper k b := by
  have h := impossible hk o sf size
  unfold Flat at h
  push Not at h
  obtain ⟨u,ou,cu,a,b,oa,ob,na,nb,eq,d⟩ := h
  exact ⟨u,a,b,ou,cu,oa,ob,na,nb,eq,d⟩

theorem no_twist (hk : 0 < k) (o : Odd k) (sf : Squarefree k)
    (size : 2 ≤ k.primeFactors.card) (d : ℕ) (dv : d ∣ k) (f : ℤ → Bit) :
    ¬ ∀ u x : ℤ, Odd u → u.natAbs.Coprime k → Odd x → ¬(k:ℤ) ∣ x →
      upper k (x*u) + upper k x = if (d:ℤ) ∣ x then f u else 0 := by
  intro h
  obtain ⟨u,a,b,ou,cu,oa,ob,na,nb,eq,v⟩ := witness hk o sf size
  apply v
  have r (x : ℤ) : (d:ℤ) ∣ x ↔ d ∣ x.natAbs.gcd k := by
    rw [Int.natCast_dvd]
    exact ⟨fun m => Nat.dvd_gcd m dv,fun m => dvd_trans m (Nat.gcd_dvd_left _ _)⟩
  rw [mul_comm u a,mul_comm u b,h _ _ ou cu oa na,h _ _ ou cu ob nb]
  simp only [r a,r b,eq]

end FirstPrimes.QuarterObstruction
