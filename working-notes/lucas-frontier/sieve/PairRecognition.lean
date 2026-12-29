import PairClasses

/-! Recognizing an ordinary inverse target at p, s and ps by a single zero.
Here the two-dimensional table uses the original unit coordinates (i,k).
The lower recovery function R takes the inverse of its argument as input. -/

namespace FirstPrimes.PairSpan.Recognition
open Finset
variable {p s c d i k h j : ℕ}

def U (p : ℕ) := (range p).erase 0

theorem rangeU : i ∈ U p ↔ i ≠ 0 ∧ i<p := by simp [U]

theorem unit (pp : p.Prime) (hi : i ∈ U p) : i.Coprime p := by
  obtain ⟨ne,lt⟩ := rangeU.mp hi
  exact (pp.coprime_iff_not_dvd.mpr
    (fun e => (Nat.not_le.mpr lt) (Nat.le_of_dvd (by omega : 0 < i) e))).symm

theorem idInv (hp : 1<p) (ci : i.Coprime p) : i * inv p i ≡ 1 [MOD p] := by
  rw [mul_comm]
  exact (inv_spec hp ci).2

theorem coInv (hp : 1<p) (ci : i.Coprime p) : (inv p i).Coprime p :=
  Nat.coprime_of_mul_modEq_one _ (inv_spec hp ci).2

theorem resU (hp : 1<p) (ci : i.Coprime p) : i%p ∈ U p :=
  rangeU.mpr ⟨nonzero_res hp ci,Nat.mod_lt _ (by omega)⟩

theorem coEq (hp : 1<p) (ci : i.Coprime p) (e : j ≡ i [MOD p]) : j.Coprime p :=
  Nat.coprime_of_mul_modEq_one _ ((e.mul_right _).trans (idInv hp ci))

def z (p s c : ℕ) := c * inv p s
def label (p s c i : ℕ) := (2*z p s c * inv p i)%p
def cls (p s d k : ℕ) := p * label s p d k / s
def anchor (p s d r : ℕ) := (2*z s p d * inv s r)%s

theorem anchor_eq (sp : s.Prime) (os : Odd s) (co : p.Coprime s)
    (cd : d.Coprime s) (hi : i ∈ U s) :
    anchor p s d i ∈ U s ∧ label s p d (anchor p s d i) = i := by
  have hp := sp.one_lt
  have cz := (Nat.coprime_two_left.mpr os).mul_left (cd.mul_left (coInv hp co))
  have ci := unit sp hi
  have a := resU hp (cz.mul_left (coInv hp ci))
  have eq : anchor p s d i * i ≡ 2*z s p d [MOD s] := by
    unfold anchor
    apply ((Nat.mod_modEq _ _).mul_right i).trans
    rw [mul_assoc]
    simpa [z] using ((inv_spec hp ci).2.mul_left (2*z s p d))
  have g := eq.mul_right (inv s (anchor p s d i))
  rw [mul_comm _ i,mul_assoc] at g
  have f := (idInv hp (unit sp a)).mul_left i
  rw [mul_one] at f
  have g' := g.symm.trans f
  unfold Nat.ModEq at g'
  rw [Nat.mod_eq_of_lt (rangeU.mp hi).2] at g'
  exact ⟨a,g'⟩

theorem anchor_pair (pp : p.Prime) (sp : s.Prime) (os : Odd s) (lt : p<s)
    (cd : d.Coprime s) :
    let k₀ := anchor p s d 1
    let k₁ := anchor p s d (s/p+1)
    k₀ ∈ U s ∧ k₁ ∈ U s ∧ cls p s d k₀=0 ∧ cls p s d k₁=1 := by
  have co := (Nat.coprime_primes pp sp).mpr lt.ne
  have hp := pp.one_lt
  have r := Nat.mod_lt s (by omega : 0<p)
  have de := Nat.mod_add_div s p
  have upper : s/p+1<s := by
    have g := Nat.mul_le_mul_right (s/p) hp
    rw [Nat.succ_mul,one_mul] at g
    have := Nat.div_pos lt.le (by omega : 0<p)
    omega
  have lo : 1*s ≤ p*(s/p+1) := by rw [Nat.mul_succ];omega
  have hi : p*(s/p+1)<(1+1)*s := by rw [Nat.mul_succ];omega
  obtain ⟨a,ha⟩ := anchor_eq sp os co cd (i:=1) (rangeU.mpr ⟨by decide,by omega⟩)
  obtain ⟨b,hb⟩ := anchor_eq sp os co cd (i:=s/p+1) (rangeU.mpr ⟨Nat.succ_ne_zero _,upper⟩)
  exact ⟨a,b,by rw [cls,ha,mul_one,Nat.div_eq_of_lt lt],
    by rw [cls,hb,Nat.div_eq_of_lt_le lo hi]⟩

def grid (co : p.Coprime s) (i k : ℕ) := (Nat.chineseRemainder co i k).val

def top (co : p.Coprime s) (c i k : ℕ) := sig p s (c*inv (p*s) (grid co i k))

def low (p s c i : ℕ) := H p (z p s c * inv p i) + H p (z p s c)

theorem coord (hp : 1<p) (cs : s.Coprime p) (ci : i.Coprime p)
    {u a : ℕ} (ua : u*a ≡ 1 [MOD p]) (ui : u ≡ i [MOD p]) (cd : c ≡ d [MOD p]) :
    2*(c*a) ≡ s*label p s d i [MOD p] := by
  have ai' : a ≡ inv p i [MOD p] := by
    apply Nat.ModEq.cancel_right_of_coprime ci.symm
    rw [mul_comm a]
    exact ((ui.mul_right a).symm.trans ua).trans (inv_spec hp ci).2.symm
  apply ((cd.mul ai').mul_left 2).trans
  apply Nat.ModEq.trans _ (((Nat.mod_modEq _ _).mul_left s).symm)
  unfold z
  have f := (idInv hp cs).symm.mul_right (2*(d*inv p i))
  rw [one_mul,show s*inv p s*(2*(d*inv p i))=s*(2*(d*inv p s)*inv p i) by ring] at f
  exact f

theorem top_formula (pp : p.Prime) (sp : s.Prime) (op : Odd p) (os : Odd s)
    (co : p.Coprime s) (cd : c ≡ d [MOD s]) (hi : i ∈ U p) (hk : k ∈ U s) :
    top co c i k = column p (weight p s) (cls p s d k) (label p s c i) := by
  have hp := pp.one_lt
  have hs := sp.one_lt
  have he := (Nat.chineseRemainder co i k).property
  have ci := unit pp hi
  have ck := unit sp hk
  have cg : (grid co i k).Coprime (p*s) := (coEq hp ci he.1).mul_right (coEq hs ck he.2)
  have invg := idInv (hp.trans_le (Nat.le_mul_of_pos_right _ sp.pos)) cg
  have ep := coord hp co.symm ci (invg.of_dvd (dvd_mul_right p s)) he.1 (Nat.ModEq.refl c)
  have es := coord hs co ck (invg.of_dvd (dvd_mul_left s p)) he.2 cd
  have e : 2*(c * inv (p*s) (grid co i k)) ≡
      s*label p s c i+p*label s p d k [MOD p*s] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    exact ⟨ep.trans ((Nat.add_mul_mod_self_left _ _ _).symm),
      es.trans (by rw [add_comm]; exact (Nat.add_mul_mod_self_left _ _ _).symm)⟩
  have xl : label p s c i<p := Nat.mod_lt _ pp.pos
  have yl : label s p d k<s := Nat.mod_lt _ sp.pos
  rw [top,target_table op os xl yl e,floor_weight op os _ xl,compress sp.pos]
  rfl

theorem top_one (pp : p.Prime) (sp : s.Prime) (co : p.Coprime s) (c : ℕ) :
    top co c 1 1 = sig p s c := by
  have he := (Nat.chineseRemainder co 1 1).property
  have ge : grid co 1 1 ≡ 1 [MOD p*s] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp he
  have hm := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p sp.pos)
  rw [top,inv_unique hm hm (by rw [one_mul];exact ge),mul_one]

def spike (h i : ℕ) : Bit := 1 + if i=h then 1 else 0

theorem jump_label (pp : p.Prime) (neg : h+2*z p s c ≡ 0 [MOD p]) (hl : h<p)
    (hi : i ∈ U p) (hj : j+1<p) :
    let x := label p s c i
    column p (weight p s) j x + column p (weight p s) (j+1) x =
      spike h (((j+1)*i)%p) := by
  intro x
  have ci := unit pp hi
  have e : x*i ≡ 2*z p s c [MOD p] := by
    apply ((Nat.mod_modEq _ _).mul_right i).trans
    rw [mul_assoc]
    simpa only [mul_one] using ((inv_spec pp.one_lt ci).2.mul_left (2*z p s c))
  have e' : x*i+h ≡ 0 [MOD p] := (e.add_right h).trans (by rw [add_comm];exact neg)
  have xl : x<p := Nat.mod_lt _ pp.pos
  have eq : x+j+1=p ↔ (j+1)*i%p=h := by
    rw [← Nat.mod_eq_of_lt hl]
    change x+j+1=p ↔ (j+1)*i ≡ h [MOD p]
    constructor
    · intro a
      apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (x*i))
      rw [← add_mul,← add_assoc,a]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p i)).trans e'.symm
    · intro a
      have b := (a.add_left (x*i)).trans e'
      rw [← add_mul,← add_assoc] at b
      have dv := ci.symm.dvd_of_dvd_mul_right (Nat.modEq_zero_iff_dvd.mp b)
      obtain ⟨n,hn⟩ := dv
      rcases n with _|_|n
      · simp at hn
      · simpa using hn
      · rw [Nat.mul_succ,Nat.mul_succ] at hn;omega
  rw [jump,spike]
  simp only [eq]

def contrast (p s d : ℕ) (E : ℕ → ℕ → Bit) (i : ℕ) : Bit :=
  E i (anchor p s d 1) + E i (anchor p s d (s/p+1))

def pattern (p h : ℕ) (v : ℕ → Bit) := ∀ i ∈ U p, v i = spike h i

theorem contrast_eq (pp : p.Prime) (sp : s.Prime) (op : Odd p) (os : Odd s) (lt : p<s)
    (co : p.Coprime s) (cd : c ≡ d [MOD s]) (ud : d.Coprime s)
    (neg : h+2*z p s c ≡ 0 [MOD p]) (hl : h<p)
    (E : ℕ → ℕ → Bit)
    (eq : ∀ i ∈ U p, ∀ k ∈ U s, E i k=top co c i k+sig p s c) :
    pattern p h (contrast p s d E) := by
  obtain ⟨ha,hb,a,b⟩ := anchor_pair pp sp os lt ud
  intro i hi
  have J := jump_label pp neg hl hi (j:=0) pp.one_lt
  simp only [zero_add,one_mul,Nat.mod_eq_of_lt (rangeU.mp hi).2] at J
  rw [contrast,eq _ hi _ ha,eq _ hi _ hb,top_formula pp sp op os co cd hi ha,
    top_formula pp sp op os co cd hi hb,a,b]
  linear_combination J + twice (sig p s c)

def R (p : ℕ) (v : ℕ → Bit) (w : ℕ) : Bit :=
  ∑ i ∈ U p, v i * weight p w i

def A (p s d : ℕ) (v : ℕ → Bit) (i k : ℕ) : Bit :=
  R p v (s*inv p i) + R p v (inv p i) +
    ∑ j ∈ range (cls p s d k), v (((j+1)*i)%p)

theorem recover_low (pp : p.Prime) (op : Odd p) (neg : h+2*z p s c ≡ 0 [MOD p])
    (hh : h ∈ U p) {v : ℕ → Bit} (hv : pattern p h v) (hi : i ∈ U p) :
    R p v (inv p i) = low p s c i :=
  recover pp.one_lt op (coInv pp.one_lt (unit pp hi)) (unit pp hh) (rangeU.mp hh).2 neg v 1 hv

theorem recover_top (pp : p.Prime) (sp : s.Prime) (op : Odd p) (os : Odd s)
    (co : p.Coprime s) (cd : c ≡ d [MOD s])
    (neg : h+2*z p s c ≡ 0 [MOD p]) (hh : h ∈ U p)
    {v : ℕ → Bit} (hv : pattern p h v) (hi : i ∈ U p) (hk : k ∈ U s) :
    A p s d v i k = top co c i k := by
  let x := label p s c i
  have xl : x<p := Nat.mod_lt _ pp.pos
  have ci := unit pp hi
  have cw := coInv pp.one_lt ci
  have base : R p v (s*inv p i) + R p v (inv p i) = column p (weight p s) 0 x := by
    have l := recover pp.one_lt op (co.symm.mul_left cw) (unit pp hh)
      (rangeU.mp hh).2 neg v 1 hv
    have r := recover_low pp op neg hh hv hi
    have b : column p (weight p s) 0 x = weight p s x := by
      simp [column,not_le.mpr xl]
    have f : H p (z p s c * (s*inv p i)) = rem p (x*s) := by
      rw [H,high_rem op,rem,rem,show 2*(z p s c * (s*inv p i))=2*z p s c*inv p i*s by ring]
      unfold x label
      rw [Nat.mod_mul_mod]
    have g : H p (z p s c * inv p i) = rem p x := by
      rw [H,high_rem op,rem,rem,← mul_assoc]
      unfold x label
      rw [Nat.mod_mod]
    change R p v _ = _ at l
    rw [l,r,low,b,weight,f,g]
    linear_combination twice (H p (z p s c))
  have steps (n) (hn : n<p) :
      column p (weight p s) 0 x + (∑ j ∈ range n, v (((j+1)*i)%p)) =
        column p (weight p s) n x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := jump_label pp neg (rangeU.mp hh).2 hi hn
      have hy := unit pp (rangeU.mpr ⟨Nat.succ_ne_zero n,hn⟩)
      rw [sum_range_succ,← add_assoc,ih (by omega),hv _ (resU pp.one_lt (hy.mul_left ci))]
      change column p _ _ x + column p _ _ x = _ at e
      linear_combination twice (column p (weight p s) n x) - e
  have bound : cls p s d k<p := by
    rw [cls,Nat.div_lt_iff_lt_mul sp.pos]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ sp.pos) pp.pos
  rw [A,top_formula pp sp op os co cd hi hk,base]
  exact steps _ bound

theorem from_c (pp : p.Prime) (op : Odd p) (co : p.Coprime s) (cp : c.Coprime p) :
    ∃ h ∈ U p, h+2*z p s c ≡ 0 [MOD p] := by
  have cy := (Nat.coprime_two_left.mpr op).mul_left (cp.mul_left (coInv pp.one_lt co.symm))
  let y := 2*z p s c
  have y0 : y%p ≠ 0 := nonzero_res pp.one_lt cy
  have yl := Nat.mod_lt y pp.pos
  refine ⟨p-y%p,rangeU.mpr ⟨by omega,by omega⟩,?_⟩
  apply (((Nat.mod_modEq y p).symm).add_left _).trans
  rw [Nat.sub_add_cancel yl.le]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)

theorem from_h (pp : p.Prime) (sp : s.Prime) (op : Odd p) (co : p.Coprime s)
    (ud : d.Coprime s) (hh : h ∈ U p) :
    ∃ c, c.Coprime p ∧ c.Coprime s ∧ c ≡ d [MOD s] ∧ h+2*z p s c ≡ 0 [MOD p] := by
  obtain ⟨ne,lt⟩ := rangeU.mp hh
  have sub := unit pp (i:=p-h) (rangeU.mpr ⟨by omega,by omega⟩)
  have ct := Nat.coprime_two_left.mpr op
  have cp := (sub.mul_left (coInv pp.one_lt ct)).mul_left co.symm
  obtain ⟨c,ec,ed⟩ := Nat.chineseRemainder co ((p-h)*inv p 2*s) d
  refine ⟨c,coEq pp.one_lt cp ec,coEq sp.one_lt ud ed,ed,?_⟩
  have e : 2*z p s c ≡ p-h [MOD p] := by
    apply ((ec.mul_right (inv p s)).mul_left 2).trans
    rw [show 2*((p-h)*inv p 2*s*inv p s)=(p-h)*(2*inv p 2)*(s*inv p s) by ring]
    simpa only [mul_one] using (((idInv pp.one_lt ct).mul_left (p-h)).mul (idInv pp.one_lt co.symm))
  apply (e.add_left h).trans
  rw [Nat.add_sub_of_le lt.le]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)

theorem low_eq (s : ℕ) (cd : c ≡ d [MOD p]) (i : ℕ) : low p s c i = low p s d i := by
  have e := cd.mul_right (inv p s)
  have f := e.mul_right (inv p i)
  unfold low H high z
  unfold Nat.ModEq at e f
  rw [e,f]

def oneZero (p : ℕ) (v : ℕ → Bit) := ∃! i, i ∈ U p ∧ v i = 0

theorem unique_iff (p : ℕ) (v : ℕ → Bit) : oneZero p v ↔ ∃ h ∈ U p, pattern p h v := by
  constructor
  · rintro ⟨h,⟨hh,hz⟩,only⟩
    refine ⟨h,hh,?_⟩
    intro i hi
    by_cases e : i=h
    · rw [e,hz,spike,if_pos rfl,twice]
    · have ne : v i ≠ 0 := fun t => e (only i ⟨hi,t⟩)
      rw [spike,if_neg e,add_zero]
      exact (show ∀ b : Bit, b ≠ 0 → b = 1 by decide) _ ne
  · rintro ⟨h,hh,hv⟩
    refine ⟨h,⟨hh,by rw [hv h hh,spike,if_pos rfl,twice]⟩,?_⟩
    rintro i ⟨hi,e⟩
    by_contra ne
    rw [hv i hi,spike,if_neg ne,add_zero] at e
    exact one_ne_zero e

/-- Ordinary inverse target with c fixed modulo s and free modulo p. -/
def ordinary (co : p.Coprime s) (d : ℕ) (B D : ℕ → Bit) (E : ℕ → ℕ → Bit) :=
  ∃ c, c.Coprime p ∧ c.Coprime s ∧ c ≡ d [MOD s] ∧
    (∀ i ∈ U p, B i = low p s c i) ∧
    (∀ k ∈ U s, D k = low s p c k) ∧
    (∀ i ∈ U p, ∀ k ∈ U s, E i k = top co c i k + sig p s c)

/-- Equations with c eliminated. Only oneZero is nonlinear. -/
def recognized (p s d : ℕ) (B D : ℕ → Bit) (E : ℕ → ℕ → Bit) :=
  let v := contrast p s d E
  (∀ i ∈ U p, B i = R p v (inv p i)) ∧
  (∀ k ∈ U s, D k = low s p d k) ∧
  (∀ i ∈ U p, ∀ k ∈ U s, E i k = A p s d v i k + A p s d v 1 1) ∧
  oneZero p v

/-- Exact recognition of a full ordinary target for arbitrary output tables.
Thus the equivalence applies also to tables obtained by the floor operator. -/
theorem recognition_iff (pp : p.Prime) (sp : s.Prime) (op : Odd p) (os : Odd s)
    (lt : p<s) (co : p.Coprime s) (ud : d.Coprime s)
    (B D : ℕ → Bit) (E : ℕ → ℕ → Bit) :
    ordinary co d B D E ↔ recognized p s d B D E := by
  have ip : 1 ∈ U p := rangeU.mpr ⟨by decide,pp.one_lt⟩
  have ks : 1 ∈ U s := rangeU.mpr ⟨by decide,sp.one_lt⟩
  constructor
  · rintro ⟨c,cp,_,cd,b,l,e⟩
    obtain ⟨h,hh,neg⟩ := from_c pp op co cp
    have hv := contrast_eq pp sp op os lt co cd ud neg (rangeU.mp hh).2 E e
    refine ⟨?_,?_,?_,(unique_iff _ _).mpr ⟨h,hh,hv⟩⟩
    · exact fun i hi => (b i hi).trans (recover_low pp op neg hh hv hi).symm
    · exact fun k hk => (l k hk).trans (low_eq p cd k)
    · intro i hi k hk
      rw [e _ hi _ hk,recover_top pp sp op os co cd neg hh hv hi hk,
        recover_top pp sp op os co cd neg hh hv ip ks,top_one pp sp]
  · rintro ⟨b,l,e,u⟩
    obtain ⟨h,hh,hv⟩ := (unique_iff _ _).mp u
    obtain ⟨c,cp,cs,cd,neg⟩ := from_h pp sp op co ud hh
    refine ⟨c,cp,cs,cd,?_,?_,?_⟩
    · exact fun i hi => (b i hi).trans (recover_low pp op neg hh hv hi)
    · exact fun k hk => (l k hk).trans (low_eq p cd k).symm
    · intro i hi k hk
      rw [e _ hi _ hk,recover_top pp sp op os co cd neg hh hv hi hk,
        recover_top pp sp op os co cd neg hh hv ip ks,top_one pp sp]

#print axioms recognition_iff
end FirstPrimes.PairSpan.Recognition
