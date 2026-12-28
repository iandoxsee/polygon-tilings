import FirstPrimes.NoReducedSigns

/-! Re-express equation (1) with integer division, a test for a square
in the finite field and both signed variables. Construct prime lists from
arithmetic data instead of requiring abstract Level, Full or Covers inputs. -/
namespace FirstPrimes.SignAudit
open FirstPrimes.TransferBits FirstPrimes.FloorBoundary FirstPrimes.UnitOrbit
open FirstPrimes.ExceptionalOrbit FirstPrimes.ThreeCharacter FirstPrimes.ResidueMoves
open Finset

variable {m d q : ℕ} [Fact q.Prime]

def interval (m : ℕ) (x : ℤ) : ZMod 2 :=
  ↑(∑ j ∈ range m with m.Coprime j ∧ m<6*j ∧ 2*j<m, x*(j:ℤ)/(m:ℤ))

open scoped Classical in
def SignLaw (m d q : ℕ) [Fact q.Prime] (e : ZMod 2) : Prop :=
  ∀ x u : ℤ, Odd x → ¬(m:ℤ) ∣ x → Odd u → u.natAbs.Coprime m →
    interval m (x*u) + interval m x =
      if (d:ℤ) ∣ x ∧ ¬IsSquare (u:ZMod q) then e else 0

theorem interval_eq (hm : 0<m) (x : ℤ) : interval m x = J m x := by
  unfold interval J indices
  congr 1
  apply sum_congr rfl
  intro j _
  symm
  have hi : (0:ℤ) < m := by exact_mod_cast hm
  have hr : (0:ℚ) < m := by exact_mod_cast hm
  rw [Int.floor_eq_iff,← mul_div_assoc,le_div_iff₀ hr,div_lt_iff₀ hr]
  constructor
  · exact_mod_cast Int.ediv_mul_le (x*j) hi.ne'
  · exact_mod_cast Int.lt_ediv_add_one_mul_self (x*j) hi

theorem restrict (hm : 0<m) {e : ZMod 2} (law : SignLaw m d q e)
    (x : ℤ) (ox : Odd x) (nx : ¬ (m:ℤ) ∣ x) (u : ℕ) (hu : u.Coprime (6*m)) :
    J m (x*u) + J m x = if (d:ℤ) ∣ x then e*bit (u:ZMod q) else 0 := by
  obtain ⟨c,t⟩ := Nat.coprime_mul_iff_right.mp hu
  have ou := Nat.coprime_two_right.mp (c.coprime_dvd_right (by decide : 2 ∣ 6))
  have r := law x u ox nx (by exact_mod_cast ou) (by simpa using t)
  rw [interval_eq hm,interval_eq hm,Int.cast_natCast] at r
  rw [r,bit]
  simp only [quadraticChar_neg_one_iff_not_isSquare]
  split_ifs <;> simp_all

theorem invariant (hm : 0<m) {e : ZMod 2} (law : SignLaw m d q e)
    (cond : e=0 ∨ 3 ∣ d) : Invariant m := by
  intro x ox ne nx u hu
  have r := restrict hm law x ox nx u hu
  have z : J m (x*u)+J m x=0 := by
    rw [r]
    split
    next dvd =>
      rcases cond with h|h
      · rw [h,zero_mul]
      · exact (ne (Int.emod_eq_zero_of_dvd (dvd_trans (by exact_mod_cast h : (3:ℤ) ∣ d) dvd))).elim
    · rfl
  exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add,z])

theorem either (hm : 0<m) {e : ZMod 2} (law : SignLaw m d q e) :
    Invariant m ∨ Twist m d q := by
  by_cases z : e=0
  · exact Or.inl (invariant hm law (Or.inl z))
  have o : e=1 := by
    have : ∀ a : ZMod 2, a≠0 → a=1 := by decide
    exact this e z
  right
  intro x ox _ nx u hu
  rw [restrict hm law x ox nx u hu,o,one_mul]

theorem level (hm : 0<m) (om : Odd m) (size : 2 ≤ m.primeFactors.card) :
    Level m m.primeFactors.toList := by
  refine ⟨hm,om,by rw [prod_toList];exact Nat.prod_primeFactors_dvd _,?_,nodup_toList _,by simpa⟩
  intro r hr
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (mem_toList.mp hr)
  exact ⟨pr,Odd.of_dvd_nat om dv⟩

theorem full (hm : 0<m) : Full m m.primeFactors.toList :=
  fun _ hp d => mem_toList.mpr (Nat.mem_primeFactors.mpr ⟨hp,d,hm.ne'⟩)

theorem two_primes {a b : ℕ} (hm : 0<m) (pa : a.Prime) (pb : b.Prime)
    (da : a ∣ m) (db : b ∣ m) (ne : a ≠ b) : 2 ≤ m.primeFactors.card := by
  have sub : ({a,b} : Finset ℕ) ⊆ m.primeFactors := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨pa,da,hm.ne'⟩,Nat.mem_primeFactors.mpr ⟨pb,db,hm.ne'⟩⟩
  simpa [ne] using card_le_card sub

/-- No hypothesis about a primitive prime, path, period or list of primes. -/
theorem adjoined (o : Odd m) (no : ¬3 ∣ m) (eq : m=d*q)
    (big : 1<d) (hq : 7≤q) (sf : ∀ p : ℕ, p.Prime → ¬ p*p ∣ m) (e : ZMod 2) :
    ¬ SignLaw m d q e := by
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
  exact fun law => NoReducedSigns.adjoined l up no (full hm) cv eq co big hq (either hm law)

theorem paired {k : ℕ} (o : Odd k) (div : 3 ∣ k) (dq : q ∣ 3*k) (hq : 3<q)
    (dd : 3 ∣ d) (sf : ∀ p : ℕ, p.Prime → p ≠ 3 → ¬ p*p ∣ 3*k) (e : ZMod 2) :
    ¬ SignLaw (3*k) d q e := by
  have hp : q.Prime := Fact.out
  have hk : 0<k := by obtain ⟨b,hb⟩ := o;omega
  have qk : q ∣ k := (hp.dvd_mul.mp dq).resolve_left
    (fun d => hq.not_ge (Nat.le_of_dvd (by decide : 0<3) d))
  have l := level hk o (two_primes hk Nat.prime_three hp div qk hq.ne)
  have up : Level (3*k) k.primeFactors.toList :=
    ⟨by omega,Odd.mul (by decide) o,dvd_mul_of_dvd_right l.dvd _,l.hp,l.nd,l.len⟩
  have fl : Full (3*k) k.primeFactors.toList := by
    intro p pr dv
    apply full hk p pr
    exact (pr.dvd_mul.mp dv).elim (fun h => dvd_trans h div) id
  have cv : Covers (3*k) k.primeFactors.toList :=
    fun p pr dv ne => ⟨fl _ pr dv,sf _ pr ne⟩
  exact fun law => NoReducedSigns.paired l up div cv fl (invariant (by omega) law (Or.inr dd))

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem fifteen (e : ZMod 2) : ¬ SignLaw 15 3 5 e := by
  intro law
  have h := law 1 11 (by decide) (by decide) (by decide) (by decide)
  rw [if_neg (fun he => (by decide : ¬(↑(3:ℕ):ℤ) ∣ 1) he.1)] at h
  exact (by decide +kernel :
    interval 15 (1*11) + interval 15 1 ≠ 0) h

theorem five {e : ZMod 2} (law : SignLaw 5 1 5 e) : e = 1 := by
  have z := restrict (by decide) law 1 (by decide) (by decide) 13 (by decide)
  rw [if_pos (by decide),← interval_eq (by decide : 0<5),← interval_eq (by decide : 0<5),
    show bit (↑(13:ℕ):ZMod 5) = 1 by decide +kernel,mul_one] at z
  exact z.symm.trans (by decide +kernel)

theorem twentyfive (e : ZMod 2) : ¬ SignLaw 25 1 5 e := by
  intro law
  have f (u : ℕ) (hu : u.Coprime (6*25)) := restrict (by decide) law 1 (by decide) (by decide) u hu
  have a := f 53 (by decide)
  have b := f 7 (by decide)
  rw [if_pos (by decide),← interval_eq (by decide : 0<25),← interval_eq (by decide : 0<25),
    show bit (↑(53:ℕ):ZMod 5) = 1 by decide +kernel,mul_one] at a
  rw [if_pos (by decide),← interval_eq (by decide : 0<25),← interval_eq (by decide : 0<25),
    show bit (↑(7:ℕ):ZMod 5) = 1 by decide +kernel,mul_one] at b
  exact (by decide +kernel :
    interval 25 (1*↑(53:ℕ)) + interval 25 1 ≠
    interval 25 (1*↑(7:ℕ)) + interval 25 1) (a.trans b.symm)

end FirstPrimes.SignAudit
