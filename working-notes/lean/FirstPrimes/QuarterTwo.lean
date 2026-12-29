import FirstPrimes.QuarterTransport

/-! Doubling as a period of the quarter changes. -/
namespace FirstPrimes.QuarterTwo
open FirstPrimes.TransferBits FirstPrimes.ResidueMoves FirstPrimes.VanishingBridge
open FirstPrimes.Adjacent FirstPrimes.LeafParity FirstPrimes.ReducedOrder
open FirstPrimes.QuarterObstruction FirstPrimes.QuarterTransport
open FirstPrimes.FourTerm FirstPrimes.QuarterOrbit FirstPrimes.NormalizePair
open Finset

variable {k : ℕ} {ps : List ℕ} {x u t : ℤ}

local notation "H" => extendJ

/-- The failure of symmetry in the first row. -/
noncomputable def diff (k : ℕ) (ps : List ℕ) (x : ℤ) :=
  H k ps x 1 + H k ps 1 x

def Stable (k : ℕ) (ps : List ℕ) := ∀ x u : ℤ, u.natAbs.Coprime k →
  diff k ps (u*x) = diff k ps x

theorem stable (l : Level k ps) (full : FloorBoundary.Full k ps)
    (ot : Odd t) (ct : t.natAbs.Coprime k) (period : Period k t)
    (n : ℕ) (p : t^n ≡ 2 [ZMOD (k:ℤ)] ∨ t^n ≡ -2 [ZMOD (k:ℤ)]) :
    Stable k ps := by
  intro x u cu
  have h (a b : ℤ) (e : a ≡ b [ZMOD (k:ℤ)]) : diff k ps a = diff k ps b := by
    unfold diff
    rw [respect l e (Int.ModEq.refl _),respect l (Int.ModEq.refl _) e]
  by_cases nx : (k:ℤ) ∣ x
  · exact h _ _ (Int.modEq_iff_dvd.mpr (dvd_sub nx (dvd_mul_of_dvd_right nx _)))
  obtain ⟨v,ov,ve⟩ := lift_odd l.odd u
  have cv : v.natAbs.Coprime k := (gcd_eq ve).trans cu
  rw [← h _ _ (ve.mul_right x)]
  have e := iterate l full ot ct period ov cv nx n
  have a (z : ℤ) : H k ps (t^n*z) 1 = H k ps 1 z := by
    rw [(laws l).swap 1 z]
    rcases p with p|p
    · exact respect l (p.mul_right z) (Int.ModEq.refl _)
    · rw [respect l (p.mul_right z) (Int.ModEq.refl _),neg_mul,(laws l).neg]
  unfold changeAt at e
  rw [mul_left_comm v (t^n),a,a] at e
  exact (by decide : ∀ a b c d : Bit, b+d=a+c → a+b=c+d) _ _ _ _ e

theorem class_eq (l : Level k ps) (s : Stable k ps) {a b : ℤ}
    (e : a.natAbs.gcd k = b.natAbs.gcd k) : diff k ps a = diff k ps b := by
  letI : NeZero k := ⟨l.pos.ne'⟩
  obtain ⟨v,av⟩ := UnitOrbit.as_unit l.pos a
  obtain ⟨w,bw⟩ := UnitOrbit.as_unit l.pos b
  let r := v*w⁻¹
  have c : (↑(r:ZMod k).val : ℤ).natAbs.Coprime k := by
    rw [Int.natAbs_natCast,ZMod.isUnit_iff_coprime _ _ |>.symm,ZMod.natCast_zmod_val]
    exact r.isUnit
  have eq : a ≡ (r:ZMod k).val*b [ZMOD (k:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
      av,bw,e,← mul_assoc,← Units.val_mul,show r*w=v by simp [r]]
  rw [← s b _ c]
  unfold diff
  rw [respect l eq (Int.ModEq.refl _),respect l (Int.ModEq.refl _) eq]

theorem primitive_twice (l : Level k ps) {a b : ℤ} (pr : Prim k a b) :
    Prim k (2*a) b := by
  intro p hp d e f
  rw [Int.natCast_dvd,Int.natAbs_mul,hp.dvd_mul] at e
  exact pr p hp d (Int.natCast_dvd.mpr (e.resolve_left
    (hp.coprime_iff_not_dvd.mp ((Nat.coprime_two_left.mpr l.odd).symm.of_dvd_left d)))) f

theorem pair_delta (l : Level k ps) (full : FloorBoundary.Full k ps) (sf : Squarefree k)
    (s : Stable k ps) (a b : ℤ) (pr : Prim k a b) :
    H k ps a b + H k ps (2*a) b = diff k ps (a*b) := by
  generalize hn : b.natAbs.gcd k = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
  by_cases cb : b.natAbs.Coprime k
  · obtain ⟨v,cv,f⟩ := invert l cb
    rw [f,f,mul_left_comm (v:ℤ) 2,← (laws l).swap 1,← diff]
    exact class_eq l s (by rw [Int.natAbs_mul,Int.natAbs_natCast,cv.gcd_mul_left_cancel,
      mul_comm a b,Int.natAbs_mul,cb.gcd_mul_left_cancel])
  obtain ⟨p,hp,pb,pk⟩ := Nat.Prime.not_coprime_iff_dvd.mp cb
  have pm := full p hp pk
  obtain ⟨L,rfl⟩ := pk
  have pl : 0 < L := Nat.pos_of_mul_pos_left l.pos
  have pn : ¬ p ∣ L := fun d => hp.not_isUnit (sf p (Nat.mul_dvd_mul_left p d))
  have cop := hp.coprime_iff_not_dvd.mpr pn
  obtain ⟨y,py,e⟩ := lift p L pn b (Int.natCast_dvd.mpr pb)
  have hm : a ≡ a [ZMOD (↑(p*L:ℕ):ℤ)] := Int.ModEq.refl _
  have pr' := (prim_iff hm e).mp pr
  have pa (x : ℤ) (px : Prim (p*L) x (p*y)) : (x : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => px p hp (dvd_mul_right _ _) h (dvd_mul_right _ _)
  have pd : (y : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd];exact py
  obtain ⟨u,hu⟩ := ((ZMod.isUnit_iff_coprime p L).mpr cop).exists_left_inv
  obtain ⟨t,ht⟩ := ZMod.intCast_surjective (u*(a:ZMod L))
  have et : (p:ZMod L)*t = a := by rw [ht,← mul_assoc,mul_comm _ u,hu,one_mul]
  have et' : (p:ZMod L)*↑(2*t) = ↑(2*a) := by push_cast;rw [mul_left_comm,et]
  have pr2 := primitive_twice l pr'
  rw [respect l hm e,step l pm hp cop a y t (pa _ pr') pd et pr',
      respect l (Int.ModEq.refl (2*a)) e,step l pm hp cop _ y (2*t) (pa _ pr2) pd et' pr2,
      mul_left_comm (p:ℤ) 2]
  rw [ih _ (lt_of_lt_of_eq (smaller hp pl py e) hn) _ _ (after hp a _ t pd et pr') rfl]
  exact class_eq l s ((preserved cop a t y et).trans (gcd_eq (e.mul_left a)).symm)

theorem two_cop (l : Level k ps) : (2:ℤ).natAbs.Coprime k :=
  Nat.coprime_two_left.mpr l.odd

theorem diff_unit (s : Stable k ps) (cx : x.natAbs.Coprime k) :
    diff k ps x = 0 := by
  simpa [diff,CharTwo.add_self_eq_zero] using s 1 _ cx

theorem increment (l : Level k ps) (full : FloorBoundary.Full k ps) (sf : Squarefree k)
    (s : Stable k ps) (y : ℤ) :
    H k ps 1 y + H k ps 1 (y+1) = diff k ps (y*(y+1)) := by
  have h := four l (y+1) y
  unfold AuxiliaryThree.Four at h
  rw [add_sub_cancel_left,(laws l).swap (y+1) y,add_comm (H k ps (2*y) (y+1)),
      pair_delta l full sf s y (y+1) (by
        intro p hp _ a b
        exact hp.not_dvd_one (by simpa using Int.natCast_dvd.mp (dvd_sub b a)))] at h
  exact (by decide : ∀ a b c : Bit, a+b+c=0 → b+c=a) _ _ _ h

theorem double (l : Level k ps) (s : Stable k ps) (y : ℤ) :
    H k ps 1 (2*y) + H k ps 1 y = diff k ps y := by
  rw [← s y _ (two_cop l),diff,add_comm,← (laws l).swap 1 y]

theorem merge (l : Level k ps) (full : FloorBoundary.Full k ps) (sf : Squarefree k)
    (s : Stable k ps) (y : ℤ) :
    diff k ps (y*(2*y+1)) + diff k ps ((y+1)*(2*y+1)) =
    diff k ps y + diff k ps (y+1) + diff k ps (y*(y+1)) := by
  have a := increment l full sf s (2*y)
  have b := increment l full sf s (2*y+1)
  rw [mul_assoc,s _ _ (two_cop l)] at a
  rw [show 2*y+1+1=2*(y+1) by ring,mul_comm (2*y+1) (2*(y+1)),mul_assoc 2,
    s _ _ (two_cop l)] at b
  rw [← a,← b,← double l s,← double l s (y+1),← increment l full sf s]
  exact (by decide : ∀ a b c d e : Bit, a+b+(b+c) = a+d+(c+e)+(d+e)) _ _ _ _ _

theorem vanish_at (l : Level k ps) (full : FloorBoundary.Full k ps) (sf : Squarefree k)
    (s : Stable k ps) (y : ℤ) (g : 3 ∣ k → y ≡ 2*y [ZMOD 3]) :
    diff k ps y = 0 := by
  obtain ⟨r,cr,ca,cb⟩ := QuarterCRT.choose_scale l.pos l.odd g
  rw [mul_assoc 2] at cb
  have h := merge l full sf s (y*r)
  rw [mul_comm (y*r) (2*(y*r)+1),s _ _ cb] at h
  have d := diff_unit (x:=(y*r+1)*(2*(y*r)+1)) s (by rw [Int.natAbs_mul];exact ca.mul_left cb)
  rw [d,add_zero,diff_unit s ca,add_zero,mul_comm (y*r) (y*r+1),s _ _ ca] at h
  rw [mul_comm y,s _ _ (show (r:ℤ).natAbs.Coprime k by simpa)] at h
  exact (by decide : ∀ a : Bit, a=a+a → a=0) _ h

theorem all_zero (l : Level k ps) (full : FloorBoundary.Full k ps) (sf : Squarefree k)
    (s : Stable k ps) (z : ∀ x, diff k ps x = 0) : False := by
  have inc (y : ℤ) : H k ps 1 (y+1) = H k ps 1 y := by
    have e := increment l full sf s y
    rw [z] at e
    exact (by decide : ∀ a b : Bit, a+b=0 → b=a) _ _ e
  have zz (x : ℤ) : H k ps x 1 = 0 := by
    have a (n : ℕ) : H k ps 1 n = 0 := by
      induction n with
      | zero => rw [Nat.cast_zero,(laws l).swap,mul_zero,zero_left l]
      | succ n ih => rw [Nat.cast_succ,inc,ih]
    have g := a x.natAbs
    rw [Int.natCast_natAbs] at g
    have b : H k ps 1 x = 0 := by
      rcases le_total 0 x with h|h
      · rwa [abs_of_nonneg h] at g
      · rwa [abs_of_nonpos h,(laws l).neg_right] at g
    have h := z x
    rwa [diff,b,add_zero] at h
  exact obstruction l full sf (by intro u _ a b _;rw [zz,zz,zz,zz])

theorem no_period (hk : 0 < k) (o : Odd k) (sf : Squarefree k)
    (size : 2 ≤ k.primeFactors.card) (no : ¬3 ∣ k)
    (ot : Odd t) (ct : t.natAbs.Coprime k)
    (n : ℕ) (p : t^n ≡ 2 [ZMOD (k:ℤ)] ∨ t^n ≡ -2 [ZMOD (k:ℤ)]) :
    ¬ Period k t := by
  intro per
  have l := SignAudit.level hk o size
  have f := SignAudit.full hk
  have s := stable l f ot ct per n p
  exact all_zero l f sf s (fun x => vanish_at l f sf s x (fun h => (no h).elim))

end FirstPrimes.QuarterTwo
