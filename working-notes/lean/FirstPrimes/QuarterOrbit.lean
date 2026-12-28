import FirstPrimes.QuarterCRT

/-! A second-difference obstruction. The change at a fixed multiplier
cannot depend only on the gcd class, even with arbitrary class characters. -/
namespace FirstPrimes.QuarterOrbit
open FirstPrimes.TransferBits FirstPrimes.VanishingBridge FirstPrimes.ResidueMoves
open FirstPrimes.FourTerm FirstPrimes.Adjacent FirstPrimes.LeafParity
open FirstPrimes.QuarterCRT
open FirstPrimes.FloorBoundary (Full)

variable {k : ℕ} {ps : List ℕ} {x y : ℤ}
local notation "H" => extendJ

def Same (k : ℕ) (ps : List ℕ) := ∀ u : ℤ, u.natAbs.Coprime k →
  ∀ a b : ℤ, a.natAbs.gcd k = b.natAbs.gcd k →
  H k ps (u*a) 1 + H k ps a 1 = H k ps (u*b) 1 + H k ps b 1

theorem invert (l : Level k ps) (cy : y.natAbs.Coprime k) :
    ∃ u : ℕ, u.Coprime k ∧ ∀ a : ℤ, H k ps a y = H k ps (u*a) 1 := by
  letI : NeZero k := ⟨l.pos.ne'⟩
  let u := (unit_cast cy).unit⁻¹
  let n := (u:ZMod k).val
  have en : (n : ZMod k) = u := ZMod.natCast_zmod_val _
  have cn : n.Coprime k := (ZMod.isUnit_iff_coprime _ _).mp (en.symm ▸ u.isUnit)
  refine ⟨n,cn,fun a => ?_⟩
  rw [← scaling l cn a y]
  apply respect l (Int.ModEq.refl _)
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,en,Int.cast_one]
  exact (unit_cast cy).unit.inv_val

theorem defect (l : Level k ps) (s : Same k ps)
    (cy : y.natAbs.Coprime k) {u : ℤ} (cu : u.natAbs.Coprime k) (a : ℤ) :
    H k ps (u*a) y + H k ps a y = H k ps (u*a) 1 + H k ps a 1 := by
  obtain ⟨n,cn,f⟩ := invert l cy
  rw [f,f,mul_left_comm (n:ℤ) u]
  exact s _ cu _ _ (by rw [Int.natAbs_mul,Int.natAbs_natCast,cn.gcd_mul_left_cancel])

theorem unit_product (l : Level k ps) (s : Same k ps)
    (cx : x.natAbs.Coprime k) (cy : y.natAbs.Coprime k) :
    H k ps x y = H k ps x 1 + H k ps 1 y := by
  have a := defect l s cy cx 1
  rw [mul_one,diagonal l,add_zero] at a
  exact (by decide : ∀ a b c : Bit, a+b=c → a=c+b) _ _ _ a

theorem unit_next (l : Level k ps) (s : Same k ps)
    (cx : x.natAbs.Coprime k) (cy : (x+1).natAbs.Coprime k) :
    H k ps x 1 = 0 := by
  have g := four l 1 (-x)
  unfold AuxiliaryThree.Four at g
  rw [sub_neg_eq_add,add_comm 1 x,(laws l).neg_right,(laws l).neg,(laws l).neg_right,
    unit_product l s cy cx] at g
  exact (by decide : ∀ a b c : Bit, a+b+(c+a)+c=0 → b=0) _ _ _ g

theorem next (l : Level k ps) (s : Same k ps)
    (cy : (x+1).natAbs.Coprime k) : H k ps x 1 = H k ps 1 (x+1) := by
  have d := defect l s cy (u:=2) (Nat.coprime_two_left.mpr l.odd) x
  have g := four l (x+1) x
  unfold AuxiliaryThree.Four at g
  rw [add_sub_cancel_left,(laws l).swap (x+1) x,d,(laws l).swap 1 x] at g
  exact (by decide : ∀ a b c : Bit, a+b+a+c=0 → b=c) _ _ _ g

theorem match_scale (l : Level k ps) (s : Same k ps)
    {u : ℤ} (cu : u.natAbs.Coprime k) (a : ℤ)
    (h : ∀ b : ℤ, b.natAbs.gcd k = a.natAbs.gcd k → (b+1).natAbs.Coprime k →
      H k ps b 1 = 0) : H k ps (u*a) 1 = H k ps a 1 := by
  have aux (v : ℤ) (cv : v.natAbs.Coprime k) (e : 3 ∣ k → v ≡ 1 [ZMOD 3]) :
      H k ps (v*a) 1 = H k ps a 1 := by
    obtain ⟨r,cr,j,t⟩ := choose_scale l.pos l.odd (x:=a) (y:=v*a)
      (fun d => by simpa using ((e d).mul_right a).symm)
    have z : (a*r).natAbs.gcd k = a.natAbs.gcd k := by
      rw [mul_comm,Int.natAbs_mul,Int.natAbs_natCast,cr.gcd_mul_left_cancel]
    have g := s v cv _ _ z
    rw [h _ z j,← mul_assoc,h _ _ t,add_zero] at g
    · exact (by decide : ∀ a b : Bit, 0=a+b → a=b) _ _ g
    · rw [mul_assoc,Int.natAbs_mul,cv.gcd_mul_left_cancel,z]
  by_cases e : 3 ∣ k → u ≡ 1 [ZMOD 3]
  · exact aux u cu e
  push Not at e
  obtain ⟨d,n⟩ := e
  have m : ¬ (3:ℤ) ∣ u := fun f => Nat.prime_three.not_dvd_one
    (cu.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp f) d)
  rw [Int.dvd_iff_emod_eq_zero] at m
  unfold Int.ModEq at n
  simpa only [neg_mul,(laws l).neg] using aux (-u) (by simpa) (fun _ => by unfold Int.ModEq;omega)

theorem row_units (l : Level k ps) (s : Same k ps) (cx : x.natAbs.Coprime k) :
    H k ps x 1 = 0 := by
  have g := match_scale l s cx 1 (fun b h c => unit_next l s
    (show b.natAbs.gcd k = 1 by simpa using h) c)
  rwa [mul_one,diagonal l] at g

theorem row_invariant (l : Level k ps) (s : Same k ps) (cx : x.natAbs.Coprime k)
    (a : ℤ) : H k ps (x*a) 1 = H k ps a 1 := by
  apply match_scale l s cx
  intro b _ c
  rw [next l s c,(laws l).swap,row_units l s]
  rw [Int.natAbs_mul]
  exact (show Nat.Coprime 2 k from Nat.coprime_two_left.mpr l.odd).mul_left c

theorem row_zero (l : Level k ps) (s : Same k ps) (a : ℤ) : H k ps a 1 = 0 := by
  obtain ⟨r,cr,h,_⟩ := choose_scale l.pos l.odd (x:=a) (y:=a) (fun _ => Int.ModEq.refl _)
  rw [← row_invariant l s (x:=r) (by simpa) a, mul_comm, next l s h, (laws l).swap,
    row_units l s]
  rw [Int.natAbs_mul]
  exact (show Nat.Coprime 2 k from Nat.coprime_two_left.mpr l.odd).mul_left h

open FirstPrimes.NormalizePair

theorem reduce_pair (l : Level k ps) (full : Full k ps) (sf : Squarefree k)
    (s : Same k ps) (a b : ℤ) : H k ps a b = 0 := by
  generalize hn : b.natAbs.gcd k = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
  by_cases pr : Prim k a b
  · by_cases cb : b.natAbs.Coprime k
    · obtain ⟨n,_,f⟩ := invert l cb
      rw [f,row_zero l s]
    obtain ⟨p,hp,pb,pk⟩ := Nat.Prime.not_coprime_iff_dvd.mp cb
    have pm := full p hp pk
    obtain ⟨L,rfl⟩ := pk
    have pl : 0 < L := Nat.pos_of_mul_pos_left l.pos
    have pn : ¬ p ∣ L := fun d => hp.not_isUnit (sf p (Nat.mul_dvd_mul_left p d))
    have cop := hp.coprime_iff_not_dvd.mpr pn
    obtain ⟨y,py,e⟩ := lift p L pn b (Int.natCast_dvd.mpr pb)
    have hm : a ≡ a [ZMOD (↑(p*L:ℕ):ℤ)] := Int.ModEq.refl _
    have pr' := (prim_iff hm e).mp pr
    have pa : (a : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun h => pr' p hp (dvd_mul_right _ _) h (dvd_mul_right _ _)
    have pd : (y : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd];exact py
    obtain ⟨u,hu⟩ := ((ZMod.isUnit_iff_coprime p L).mpr cop).exists_left_inv
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective (u*(a:ZMod L))
    have et : (p:ZMod L)*t = a := by rw [ht,← mul_assoc,mul_comm _ u,hu,one_mul]
    rw [respect l hm e,step l pm hp cop a y t pa pd et pr']
    exact ih _ (lt_of_lt_of_eq (smaller hp pl py e) hn) _ _ rfl
  · simp [extendJ,pr]

theorem obstruction (l : Level k ps) (full : Full k ps) (sf : Squarefree k) :
    ¬ Same k ps := fun s => QuarterPeriod.impossible l (reduce_pair l full sf s)

end FirstPrimes.QuarterOrbit
