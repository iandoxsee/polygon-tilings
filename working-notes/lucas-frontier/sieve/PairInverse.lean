import PairCut

/-! Reduction of the inverse terms at vq, including the exceptional case b=1. -/
namespace FirstPrimes.PairSpan
variable {v b q u t n w i : ℕ} {neg : Bool}

theorem scan_spec (hex : ∃ i<n, (i*u)%v=1) :
    scan v u n<n ∧ (scan v u n*u)%v=1 := by
  induction n with
  | zero => simp at hex
  | succ n ih =>
    rw [scan]
    split
    · rename_i h
      exact ⟨Nat.lt_succ_self _,beq_iff_eq.mp h⟩
    · rename_i hn
      obtain ⟨i,hi,he⟩ := hex
      have ine : i ≠ n := by rintro rfl;exact hn (beq_iff_eq.mpr he)
      have g := ih ⟨i,by omega,he⟩
      exact ⟨by omega,g.2⟩

theorem inv_spec (hv : 1<v) (hc : u.Coprime v) :
    inv v u<v ∧ inv v u*u ≡ 1 [MOD v] := by
  haveI : NeZero v := ⟨by omega⟩
  let a := (u : ZMod v)⁻¹
  have e : a.val*u ≡ 1 [MOD v] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
      Nat.cast_one,mul_comm]
    exact ZMod.coe_mul_inv_eq_one _ hc
  unfold Nat.ModEq at *
  rw [Nat.mod_eq_of_lt hv] at *
  exact scan_spec ⟨a.val,a.val_lt,e⟩

theorem inv_unique (hv : 1<v) (hi : i<v) (he : i*u ≡ 1 [MOD v]) : inv v u=i := by
  have hc := Nat.coprime_of_mul_modEq_one i (by rw [mul_comm];exact he : u*i ≡ 1 [MOD v])
  obtain ⟨hlt,eq⟩ := inv_spec hv hc
  exact (Nat.ModEq.cancel_right_of_coprime hc.symm (eq.trans he.symm)).eq_of_lt_of_lt hlt hi

theorem inv_congr (hv : 1<v) (hc : u.Coprime v) (e : u ≡ w [MOD v]) :
    inv v w=inv v u := by
  obtain ⟨hlt,eq⟩ := inv_spec hv hc
  exact inv_unique hv hlt ((e.symm.mul_left _).trans eq)

def Sign (neg : Bool) (q n : ℕ) : Prop :=
  if neg then q+1 ≡ 0 [MOD n] else q ≡ 1 [MOD n]

theorem Sign.restrict (hs : Sign neg q n) (dv : v ∣ n) : Sign neg q v := by
  cases neg <;> exact Nat.ModEq.of_dvd dv hs

def shift (neg : Bool) (n w : ℕ) : ℕ :=
  (if neg then n+1-w else w+n-1)%n

theorem shift_eq (hs : Sign neg q n) (hw : 0<w) (hw' : w<n) :
    1+q*shift neg n w ≡ w [MOD n] := by
  have hz : shift neg n w ≡ (if neg then n+1-w else w+n-1) [MOD n] := Nat.mod_mod _ _
  cases neg
  · change q ≡ 1 [MOD n] at hs
    apply ((hs.mul hz).add_left 1).trans
    simp only [Bool.false_eq_true,↓reduceIte,one_mul]
    rw [show 1+(w+n-1)=w+n by omega]
    exact Nat.add_mod_right _ _
  · change q+1 ≡ 0 [MOD n] at hs
    let z := shift true n w
    have ez : w+z ≡ 1 [MOD n] := by
      apply (hz.add_left w).trans
      change w+(n+1-w) ≡ 1 [MOD n]
      rw [Nat.add_sub_of_le (by omega),add_comm]
      exact Nat.add_mod_right _ _
    have ez' : q*z+z ≡ 0 [MOD n] := by
      simpa [add_mul] using hs.mul_right z
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl z) (by
      rw [add_assoc]
      exact ((ez'.add_left 1).trans (by simpa using ez.symm)))

theorem lift_bit (hs : Sign neg q (b*v)) (hq : 2<q) (hv : 1<v)
    (ob : Odd b) (ov : Odd v) (cq : v.Coprime q) (co : (b*u).Coprime v)
    (ht : 1+t*q ≡ u [MOD v]) :
    high (v*q) (inv (v*q) (b*(1+t*q))) =
      high (b*v) (shift neg (b*v) (b*inv v (b*u))) := by
  let c := inv v (b*u)
  have hb : 0<b := by obtain ⟨i,hi⟩ := ob;omega
  obtain ⟨cl,ce⟩ : c<v ∧ c*(b*u) ≡ 1 [MOD v] := inv_spec hv co
  have cp : 0<c := by
    by_contra! h
    rw [show c=0 by omega,zero_mul] at ce
    unfold Nat.ModEq at ce
    rw [Nat.zero_mod,Nat.mod_eq_of_lt hv] at ce
    omega
  let z := shift neg (b*v) (b*c)
  have zl : z<b*v := Nat.mod_lt _ (Nat.mul_pos hb (by omega))
  have H : 1+q*z ≡ b*c [MOD b*v] :=
    shift_eq hs (Nat.mul_pos hb cp) ((Nat.mul_lt_mul_left hb).mpr cl)
  have dv : b ∣ 1+q*z := Nat.modEq_zero_iff_dvd.mp
    ((H.of_dvd (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  let I := (1+q*z)/b
  have hi : b*I = 1+q*z := Nat.mul_div_cancel' dv
  have iv : I ≡ c [MOD v] := Nat.ModEq.mul_left_cancel' hb.ne' (by rw [hi]; exact H)
  have iq : b*I ≡ 1 [MOD q] := by
    rw [hi]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q z)).add_left 1
  have ir : I*(b*(1+t*q)) ≡ 1 [MOD v*q] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cq).mp
    refine ⟨(iv.mul (ht.mul_left b)).trans ce,?_⟩
    have r : 1+t*q ≡ 1 [MOD q] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left q t)).add_left 1
    rw [← mul_assoc,mul_comm I]
    simpa using iq.mul r
  have il : I < v*q := by
    have e := Nat.mul_le_mul_left q (show z+1≤b*v by omega)
    rw [Nat.mul_succ, mul_comm q (b*v),mul_assoc b v] at e
    exact Nat.lt_of_mul_lt_mul_left (a:=b) (by omega)
  have cut : 2*I>v*q ↔ 2*z>b*v := by
    change v*q < 2*I ↔ b*v < 2*z
    rw [← Nat.mul_lt_mul_left hb,← mul_assoc b v,mul_comm (b*v),mul_left_comm b 2,hi]
    have odd := Nat.odd_iff.mp (ob.mul ov)
    constructor
    · intro h
      by_contra! hn
      have e := Nat.mul_le_mul_left q (show 2*z+1≤b*v by omega)
      rw [Nat.mul_succ,mul_left_comm q 2] at e
      omega
    · intro h
      have e := Nat.mul_le_mul_left q h.le
      rw [mul_left_comm q 2] at e
      omega
  rw [inv_unique (hv.trans_le (Nat.le_mul_of_pos_right _ (by omega))) il ir]
  change high (v*q) I = high (b*v) z
  simp only [high,Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt zl,cut]

theorem shifted (hb : 3≤b) (hv : 1<v) (ov : Odd v) (co : u.Coprime v) :
    (high (b*v) (shift neg (b*v) (b*inv v u)):Bit) =
      (high v (inv v u):Bit) + neg.toNat := by
  let c := inv v u
  obtain ⟨cl,ce⟩ : c<v ∧ c*u ≡ 1 [MOD v] := inv_spec hv co
  have cp : 0<c := by
    by_contra! h
    rw [show c=0 by omega,zero_mul] at ce
    unfold Nat.ModEq at ce
    rw [Nat.zero_mod,Nat.mod_eq_of_lt hv] at ce
    omega
  have lo := Nat.le_mul_of_pos_right b cp
  have hi := Nat.mul_le_mul_left b (show c+1≤v by omega)
  rw [Nat.mul_succ] at hi
  have cut : 2*(b*c-1)>b*v ↔ 2*c>v := by
    have odd := Nat.odd_iff.mp ov
    constructor
    · intro H
      by_contra! hn
      have e := Nat.mul_le_mul_left b hn
      rw [mul_left_comm b 2] at e
      omega
    · intro H
      have e := Nat.mul_le_mul_left b (show v+1≤2*c by omega)
      rw [Nat.mul_succ,mul_left_comm b 2] at e
      omega
  change (high (b*v) (shift neg (b*v) (b*c)):Bit) = (high v c:Bit) + neg.toNat
  cases neg
  · have e : shift false (b*v) (b*c)=b*c-1 := by
      change (b*c+b*v-1)%(b*v)=_
      rw [show b*c+b*v-1=b*c-1+b*v by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    simp [e,high,Nat.mod_eq_of_lt cl,Nat.mod_eq_of_lt (show b*c-1<b*v by omega),cut]
  · have e : shift true (b*v) (b*c)=b*v+1-b*c :=
      Nat.mod_eq_of_lt (by omega : b*v+1-b*c<b*v)
    have odd := Nat.odd_iff.mp ov
    have bo : 2*(b*v+1-b*c)>b*v ↔ ¬2*c>v := by
      constructor
      · intro H hc
        have := cut.mpr hc
        omega
      · intro H
        have el := Nat.mul_le_mul_left b (show 2*c≤v by omega)
        rw [mul_left_comm b 2] at el
        omega
    simp only [e,high,Nat.mod_eq_of_lt cl,Nat.mod_eq_of_lt (show b*v+1-b*c<b*v by omega),bo]
    by_cases hc : 2*c>v <;> simp [hc,twice]

def rawPair (v q b t : ℕ) : Bit :=
  (high (v*q) (inv (v*q) (b*(1+t*q))):Bit) + high (v*q) (inv (v*q) b)

theorem one_pair (hq : 2<q) (co : b.Coprime q) : rawPair 1 q b t=0 := by
  have eq : 1 ≡ 1+t*q [MOD q] := by
    simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left q t)).add_left 1).symm
  have eb : b ≡ b*(1+t*q) [MOD q] := by simpa using eq.mul_left b
  rw [rawPair,one_mul,inv_congr (by omega) co eb,twice]

theorem both_bits (hs : Sign neg q (b*v)) (hq : 2<q) (hv : 1<v)
    (ob : Odd b) (ov : Odd v) (cq : v.Coprime q) (cb : b.Coprime v)
    (cu : u.Coprime v) (ht : 1+t*q ≡ u [MOD v]) :
    rawPair v q b t =
    (high (b*v) (shift neg (b*v) (b*inv v (b*u))):Bit) +
      high (b*v) (shift neg (b*v) (b*inv v b)) := by
  have e := lift_bit (t:=0) (u:=1) hs hq hv ob ov cq
    (by simpa using cb) (by simp [Nat.ModEq])
  simp only [zero_mul,add_zero,mul_one] at e
  rw [rawPair,lift_bit hs hq hv ob ov cq (cb.mul_left cu) ht,e]

theorem ordinary (hs : Sign neg q (b*v)) (hq : 2<q) (hv : 1<v)
    (ob : Odd b) (ov : Odd v) (cq : v.Coprime q) (cb : b.Coprime v)
    (cu : u.Coprime v) (ht : 1+t*q ≡ u [MOD v])
    (hb : 1<b) (e : b ≡ w [MOD v]) :
    rawPair v q b t = ((high v (inv v (w*u))+high v (inv v w):ℕ):Bit) := by
  have ho := Nat.odd_iff.mp ob
  have h3 : 3≤b := by omega
  rw [both_bits hs hq hv ob ov cq cb cu ht,shifted h3 hv ov (cb.mul_left cu),
    shifted h3 hv ov cb,inv_congr hv cb e,inv_congr hv (cb.mul_left cu) (e.mul_right u),
    Nat.cast_add,add_add_add_comm,twice,add_zero]

theorem exceptional (hs : Sign neg q v) (hq : 2<q) (hv : 1<v)
    (ov : Odd v) (cq : v.Coprime q) (cu : u.Coprime v) (ht : 1+t*q ≡ u [MOD v]) :
    rawPair v q 1 t =
      ((if neg then high v (v+1-inv v u) else high v (inv v u+v-1):ℕ):Bit) := by
  have e := both_bits (b:=1) (by simpa using hs : Sign neg q (1*v))
    hq hv (by decide) ov cq (by simp) cu ht
  have ei : inv v 1=1 := inv_unique hv hv (by simp [Nat.ModEq])
  have es : shift neg v 1=0 := by
    cases neg <;> simp [shift,add_comm 1]
  simp only [one_mul,ei,es] at e
  rw [e]
  cases neg <;> simp [high,shift]

#print axioms ordinary
#print axioms exceptional
end FirstPrimes.PairSpan
