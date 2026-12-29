import FirstPrimes.QuarterTwo

namespace FirstPrimes.QuarterTwo
open FirstPrimes.TransferBits FirstPrimes.ResidueMoves FirstPrimes.VanishingBridge
open FirstPrimes.Adjacent FirstPrimes.LeafParity FirstPrimes.QuarterTransport
open FirstPrimes.FourTerm Finset
variable {k : ℕ} {ps : List ℕ}

section
variable (l : Level k ps) (full : FloorBoundary.Full k ps) (sf : Squarefree k)
    (s : Stable k ps)
include l full sf s

theorem vanish_three {x : ℤ} (h : x%3 = 0) : diff k ps x = 0 :=
  vanish_at l full sf s x (fun _ => by unfold Int.ModEq;omega)

theorem split_div (three : 3 ∣ k) (a b : ℕ) (dv : a*b ∣ k) (no : ¬3 ∣ a*b) :
    diff k ps (a*b) = diff k ps a + diff k ps b := by
  obtain ⟨c,rfl⟩ := dv
  have ca := Nat.coprime_of_squarefree_mul sf
  have ab := Nat.coprime_of_squarefree_mul (sf.squarefree_of_dvd (dvd_mul_right _ _))
  obtain ⟨u,ua,ub⟩ := Nat.chineseRemainder ab 0 (b-1)
  obtain ⟨v,vu,vc⟩ := Nat.chineseRemainder ca u 1
  have pb : 0<b := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right l.pos)
  have e : (v:ℤ) ≡ 0 [ZMOD (a:ℤ)] := by
    simpa using Int.natCast_modEq_iff.mpr ((vu.of_dvd (dvd_mul_right a b)).trans ua)
  have f : (v:ℤ) ≡ -1 [ZMOD (b:ℤ)] := by
    have t := Int.natCast_modEq_iff.mpr ((vu.of_dvd (dvd_mul_left b a)).trans ub)
    rw [Nat.cast_sub pb,Nat.cast_one] at t
    exact t.trans (Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩)
  have h : (v:ℤ) ≡ 1 [ZMOD (c:ℤ)] := by simpa using Int.natCast_modEq_iff.mpr vc
  have odd := Odd.of_dvd_nat l.odd (dvd_mul_left c (a*b))
  have j : (2*(v:ℤ)+1)%3 = 0 := by
    have t := h.of_dvd (Int.natCast_dvd_natCast.mpr ((Nat.prime_three.dvd_mul.mp three).resolve_left no))
    norm_num [Int.ModEq] at t
    omega
  have e1 : (v:ℤ).natAbs.gcd (a*b*c) = a := by
    rw [ca.gcd_mul,ab.gcd_mul,gcd_eq e,gcd_eq f,gcd_eq h];simp
  have e2 : ((v:ℤ)+1).natAbs.gcd (a*b*c) = b := by
    rw [ca.gcd_mul,ab.gcd_mul,gcd_eq (e.add_right 1),gcd_eq (f.add_right 1),gcd_eq (h.add_right 1)]
    norm_num [show Nat.gcd 2 c = 1 from Nat.coprime_two_left.mpr odd]
  have e3 : ((v:ℤ)*(v+1)).natAbs.gcd (a*b*c) = a*b := by
    rw [ca.gcd_mul,ab.gcd_mul,gcd_eq (e.mul (e.add_right 1)),gcd_eq (f.mul (f.add_right 1)),gcd_eq (h.mul (h.add_right 1))]
    norm_num [show Nat.gcd 2 c = 1 from Nat.coprime_two_left.mpr odd]
  have r := merge l full sf s v
  rw [vanish_three l full sf s (by rw [Int.mul_emod,j];simp),
      vanish_three l full sf s (by rw [Int.mul_emod,j];simp),zero_add] at r
  have aux (x : ℤ) (d : ℕ) (dd : d ∣ a*b*c) (dx : x.natAbs.gcd (a*b*c) = d) :
      diff (a*b*c) ps x = diff (a*b*c) ps d := class_eq l s (by
    rw [Int.natAbs_natCast,Nat.gcd_eq_left_iff_dvd.mpr dd,dx])
  rw [aux _ _ (dvd_mul_right _ _) e3,aux _ _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) e1,
      aux _ _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) e2,Nat.cast_mul] at r
  exact (by decide : ∀ a b c : Bit, 0=a+b+c → c=a+b) _ _ _ r

theorem expand (three : 3 ∣ k) (a : ℕ) (dv : a ∣ k) (no : ¬3 ∣ a) :
    diff k ps a = ∑ p ∈ a.primeFactors, diff k ps p := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
  by_cases e : a = 1
  · subst a;simp [diff,CharTwo.add_self_eq_zero]
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
  obtain ⟨b,rfl⟩ := d
  have pb : 0 < b := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos dv l.pos)
  have cop := Nat.coprime_of_squarefree_mul (sf.squarefree_of_dvd dv)
  have pn : p ∉ b.primeFactors := fun h => hp.coprime_iff_not_dvd.mp cop (Nat.mem_primeFactors.mp h).2.1
  rw [Nat.primeFactors_mul hp.ne_zero pb.ne',hp.primeFactors, singleton_union,
    sum_insert pn,Nat.cast_mul,split_div l full sf s three p b dv no,ih b
      (lt_mul_of_one_lt_left pb hp.one_lt) (dvd_trans (dvd_mul_left _ _) dv)
      (fun h => no (dvd_mul_of_dvd_right h _))]

theorem change (three : 3 ∣ k) (y : ℕ) :
    extendJ k ps 1 y + extendJ k ps 1 (y+1) =
      ∑ p ∈ k.primeFactors.erase 3,
        if y%3 = 1 ∧ p ∣ y*(y+1) then diff k ps p else 0 := by
  rw [increment l full sf s]
  by_cases e : y%3 = 1
  · have no : ¬3 ∣ y*(y+1) := by rw [Nat.prime_three.dvd_mul];omega
    let d := (y*(y+1)).gcd k
    have gd : d ∣ k := Nat.gcd_dvd_right _ _
    have nd : ¬3 ∣ d := fun h => no (dvd_trans h (Nat.gcd_dvd_left _ _))
    have q : (k.primeFactors.erase 3).filter (fun p => y%3 = 1 ∧ p ∣ y*(y+1)) = d.primeFactors := by
      ext p
      unfold d
      simp only [mem_filter,mem_erase,Nat.mem_primeFactors,Nat.dvd_gcd_iff]
      have hk := l.pos.ne'
      have hd := (Nat.gcd_pos_of_pos_right (y*(y+1)) l.pos).ne'
      have h : p ∣ y*(y+1) → p ≠ 3 := by rintro h rfl;exact no h
      tauto
    rw [← sum_filter,q,← expand l full sf s three d gd nd]
    apply class_eq l s
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,Int.natAbs_natCast,
      Int.natAbs_natCast,Nat.gcd_eq_left_iff_dvd.mpr gd]
  · simp only [e,false_and,if_false,sum_const_zero]
    apply vanish_three l full sf s
    rw [Int.mul_emod]
    rcases (show (y:ℤ)%3=0 ∨ ((y:ℤ)+1)%3=0 by omega) with h|h <;> simp [h]
end

def jumps (p y : ℕ) : Prop :=
  if p%3=1 then p < y%(3*p) ∧ y%(3*p)<2*p else p ≤ y%(3*p) ∧ y%(3*p)≤2*p

instance (p y : ℕ) : Decidable (jumps p y) := by unfold jumps;infer_instance

theorem jump_change {p : ℕ} (hp : p.Prime) (big : 5 ≤ p) (y : ℕ) (d : Bit) :
    (if jumps p y then d else 0) + (if jumps p (y+1) then d else 0) =
    if y%3 = 1 ∧ p ∣ y*(y+1) then d else 0 := by
  let v := y%(3*p)
  have vl : v < 3*p := Nat.mod_lt _ (by omega)
  have c : v ≡ y [MOD 3*p] := Nat.mod_modEq _ _
  have h : v ≡ y [MOD p] := c.of_dvd (dvd_mul_left _ _)
  have g : v%3 = y%3 := c.of_dvd (dvd_mul_right _ _)
  have test (w : ℕ) (hw : w ≤ 3*p) :
      p ∣ w ↔ w=0 ∨ w=p ∨ w=2*p ∨ w=3*p := by
    constructor
    · rintro ⟨q,rfl⟩
      have q3 := Nat.le_of_mul_le_mul_left (by rwa [mul_comm 3] at hw : p*q≤p*3) hp.pos
      interval_cases q <;> simp <;> omega
    · rintro (rfl|rfl|rfl|rfl) <;> simp
  have step : (y+1)%(3*p) = if v+1=3*p then 0 else v+1 := by
    rw [← show (v+1)%(3*p) = (y+1)%(3*p) from c.add_right 1]
    split
    next t => rw [t,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have pp : p%3 ≠ 0 := by
    intro e
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  simp only [jumps,step,show y%(3*p) = v from rfl,← g,hp.dvd_mul,← h.dvd_iff (dvd_refl p),← (h.add_right 1).dvd_iff (dvd_refl p),test _ vl.le,test (v+1) (by omega)]
  clear c h g step test
  split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]
  all_goals
    rename_i last
    simp only [false_or] at last
    omega

theorem bound (l : Level k ps) {p : ℕ} (h : p ∈ k.primeFactors.erase 3) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨ne,pm⟩ := mem_erase.mp h
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp pm
  have o := Nat.odd_iff.mp (Odd.of_dvd_nat l.odd d)
  have := pr.two_le
  exact ⟨pr,by omega⟩

section
variable (l : Level k ps) (full : FloorBoundary.Full k ps) (sf : Squarefree k)
    (s : Stable k ps) (three : 3 ∣ k)
include l full sf s three

theorem row (y : ℕ) :
    extendJ k ps 1 y = ∑ p ∈ k.primeFactors.erase 3, if jumps p y then diff k ps p else 0 := by
  induction y with
  | zero =>
    rw [Nat.cast_zero,(laws l).swap,mul_zero,zero_left l]
    symm
    apply sum_eq_zero
    intro p hp
    have := (bound l hp).2
    rw [if_neg (by unfold jumps;rw [Nat.zero_mod];split <;> omega)]
  | succ y ih =>
    have a := change l full sf s three y
    rw [ih] at a
    have c : (∑ p ∈ k.primeFactors.erase 3, if jumps p y then diff k ps p else 0) +
        (∑ p ∈ k.primeFactors.erase 3, if jumps p (y+1) then diff k ps p else 0) =
        ∑ p ∈ k.primeFactors.erase 3, if y%3 = 1 ∧ p ∣ y*(y+1) then diff k ps p else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun p hp => jump_change (bound l hp).1 (bound l hp).2 y _
    rw [Nat.cast_succ]
    exact add_left_cancel (a.trans c.symm)

theorem isolate {p : ℕ} (hp : p ∈ k.primeFactors.erase 3) : diff k ps p = 0 := by
  obtain ⟨pr,big⟩ := bound l hp
  have co : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => (mem_erase.mp hp).1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp h).symm)
  have rem : p%3 ≠ 0 := fun h => Nat.prime_three.coprime_iff_not_dvd.mp co
    (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨m,rfl⟩ := (Nat.mem_primeFactors.mp (mem_erase.mp hp).2).2.1
  let z := 3*(p/3)
  obtain ⟨y,t,e⟩ := Nat.chineseRemainder (Nat.coprime_of_squarefree_mul sf) z 0
  have td : 3 ∣ m := co.dvd_of_dvd_mul_left three
  have mdy : m ∣ y := Nat.modEq_zero_iff_dvd.mp e
  have ty := dvd_trans td mdy
  have r : y ≡ z [MOD 3*p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(Nat.modEq_zero_iff_dvd.mpr ty).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 3 (p/3))).symm,t⟩
  have zy : y%(3*p) = z := Eq.trans r (Nat.mod_eq_of_lt (by unfold z;omega))
  have zy' : (2*y)%(3*p) = 2*z := Eq.trans (r.mul_left 2) (Nat.mod_eq_of_lt (by unfold z;omega))
  have x : ¬ jumps p y := by unfold jumps;rw [zy];unfold z;split <;> omega
  have w : jumps p (2*y) := by unfold jumps;rw [zy'];unfold z;split <;> omega
  have h := double l s y
  rw [vanish_three l full sf s (by exact_mod_cast Nat.mod_eq_zero_of_dvd ty),
    ← Nat.cast_ofNat (R:=ℤ) (n:=2),← Nat.cast_mul,row l full sf s three,row l full sf s three,
    ← sum_add_distrib] at h
  rw [sum_eq_single_of_mem p hp,if_pos w,if_neg x,add_zero] at h
  · exact h
  intro q hq ne
  obtain ⟨pq,bq⟩ := bound l hq
  have cop : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => (mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp h).symm)
  have qd : q ∣ m := (pq.dvd_mul.mp (Nat.mem_primeFactors.mp (mem_erase.mp hq).2).2.1).resolve_left
    (mt (Nat.prime_dvd_prime_iff_eq pq pr).mp ne)
  have zq : 3*q ∣ y := cop.mul_dvd_of_dvd_of_dvd ty (dvd_trans qd mdy)
  have off (a : ℕ) (d : 3*q ∣ a) : ¬ jumps q a := by
    unfold jumps;rw [Nat.mod_eq_zero_of_dvd d];split <;> omega
  rw [if_neg (off _ (dvd_mul_of_dvd_right zq _)),if_neg (off _ zq),add_zero]
end

/-- No odd squarefree composite level has a quarter period whose powers
contain 2 up to sign. The level may be divisible by three. -/
theorem no_period_all (hk : 0 < k) (o : Odd k) (sf : Squarefree k)
    (size : 2 ≤ k.primeFactors.card)
    (ot : Odd t) (ct : t.natAbs.Coprime k)
    (n : ℕ) (p : t^n ≡ 2 [ZMOD (k:ℤ)] ∨ t^n ≡ -2 [ZMOD (k:ℤ)]) :
    ¬ Period k t := by
  by_cases three : 3 ∣ k
  · intro per
    have l := SignAudit.level hk o size
    have f := SignAudit.full hk
    have s := stable l f ot ct per n p
    apply all_zero l f sf s
    intro x
    by_cases e : x%3=0
    · exact vanish_three l f sf s e
    let g := x.natAbs.gcd k
    have d : g ∣ k := Nat.gcd_dvd_right _ _
    have h : ¬3 ∣ g := fun a => e (Int.dvd_iff_emod_eq_zero.mp
      (Int.natCast_dvd.mpr (dvd_trans a (Nat.gcd_dvd_left _ _))))
    rw [class_eq l s (b:=(g:ℤ)) (by rw [Int.natAbs_natCast,Nat.gcd_eq_left_iff_dvd.mpr d]),
      expand l f sf s three g d h]
    apply sum_eq_zero
    intro r hr
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    exact isolate l f sf s three (mem_erase.mpr ⟨by rintro rfl;exact h dv,
      Nat.mem_primeFactors.mpr ⟨pr,dvd_trans dv d,hk.ne'⟩⟩)
  exact no_period hk o sf size three ot ct n p

end FirstPrimes.QuarterTwo
