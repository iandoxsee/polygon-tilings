import PairInverse

/-! CRT coordinates for the inverse targets. The shifts are 0, 2 and -2.
The threshold columns separate every nonempty even set of active rows. -/
namespace FirstPrimes.PairSpan
open Finset
variable {p s x y t w u : ℕ}

def Allowed (p s t x : ℕ) : Prop := x<p ∧ ¬s*x ≡ t [MOD p]

def Shifts (p s t : ℕ) : Prop :=
  t=0 ∨ t=2 ∨ t+2=p*s

def stepBit (p s x y : ℕ) : Bit := if p*s ≤ s*x+p*y then 1 else 0

theorem pivot (hp : 2<p) (lt : p+2≤s) (co : p.Coprime s)
    (ht : Shifts p s t) (hx : Allowed p s t x) (px : 0<x) :
    ∃ y, Allowed s p t y ∧ ∀ i, stepBit p s i y = if x ≤ i then 1 else 0 := by
  let k := s*x/p
  let b := s*x%p
  have pe : 0<p := by omega
  have se : 0<s := by omega
  have lo : 0<b := by
    have nz : s*x%p ≠ 0 := by
      intro e
      have dv := co.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero e)
      exact (Nat.not_le.mpr hx.1) (Nat.le_of_dvd px dv)
    unfold b;omega
  have hi : b<p := Nat.mod_lt _ pe
  have dec : b+p*k=s*x := Nat.mod_add_div _ _
  have kl : k<s := (Nat.div_lt_iff_lt_mul pe).mpr ((Nat.mul_lt_mul_left se).mpr hx.1)
  have kp : 0<k := by
    exact Nat.div_pos (le_trans (by omega : p≤s) (Nat.le_mul_of_pos_right s px)) pe
  let y := s-k
  have mark : s*x+p*y=p*s+b := by
    have h : p*k≤p*s := Nat.mul_le_mul_left p kl.le
    unfold y;rw [Nat.mul_sub];omega
  have ident : p*y ≡ b [MOD s] := by
    have r := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right s x)).add_right (p*y)
    rw [mark,zero_add] at r
    exact r.symm.trans (by simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left s p)).add_right b)
  refine ⟨y,⟨by unfold y;omega,?_⟩,?_⟩
  · intro bad
    have e := ident.symm.trans bad
    rcases ht with rfl|rfl|h
    · exact (show b≠0 by omega) (e.eq_of_lt_of_lt (by omega) se)
    · have b2 := e.eq_of_lt_of_lt (by omega) (by omega)
      apply hx.2
      rw [← dec,← b2,add_comm]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p k)).add_right b
    · have e0 : b+2 ≡ 0 [MOD s] := (e.add_right 2).trans (by rw [h];exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left s p))
      have := e0.eq_of_lt_of_lt (by omega) se
      omega
  · intro i
    have eq : p*s ≤ s*i+p*y ↔ x ≤ i := by
      constructor
      · intro h
        by_contra! h'
        have h1 := Nat.mul_le_mul_left s h'
        rw [Nat.mul_succ] at h1
        omega
      · intro h
        have := Nat.mul_le_mul_left s h
        omega
    simp only [stepBit,eq]

theorem baseline (hp : 2<p) (lt : p+2≤s) (ht : Shifts p s t) :
    ∃ y, Allowed s p t y ∧ ∀ i<p, stepBit p s i y = 0 := by
  by_cases h : t=0
  · refine ⟨1,⟨by omega,?_⟩,?_⟩
    · rw [mul_one,h]
      intro e
      have := e.eq_of_lt_of_lt (by omega) (by omega)
      omega
    · intro i hi
      have hh := Nat.mul_le_mul_left s hi
      rw [Nat.mul_succ,mul_comm s p] at hh
      exact if_neg (by rw [mul_one];omega)
  · refine ⟨0,⟨by omega,?_⟩,?_⟩
    · rw [mul_zero]
      intro e
      rcases ht with h0|h2|hm
      · contradiction
      · subst t
        have := e.eq_of_lt_of_lt (by omega) (by omega)
        omega
      · have e0 : 0+2 ≡ 0 [MOD s] := (e.add_right 2).trans (by rw [hm];exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left s p))
        have := e0.eq_of_lt_of_lt (by omega) (by omega)
        omega
    · intro i hi
      exact if_neg (by rw [mul_zero,add_zero,mul_comm p];exact Nat.not_le.mpr ((Nat.mul_lt_mul_left (by omega : 0<s)).mpr hi))

theorem high_rem {d z : ℕ} (od : Odd d) :
    (high d z : Bit) = rem d (2*z) := by
  have dp : 0<d := by obtain ⟨k,h⟩ := od; omega
  have e := Nat.mod_lt z dp
  have ho := Nat.odd_iff.mp od
  rw [high,rem,← Nat.mul_mod_mod]
  split
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    exact castParity (by omega)
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact castParity (by omega)

theorem crt_bit {z : ℕ} (op : Odd p) (os : Odd s) (hx : x<p) (hy : y<s)
    (label : 2*z ≡ s*x+p*y [MOD p*s]) :
    (high (p*s) z : Bit) = (x:Bit) + (y:Bit) + stepBit p s x y := by
  have px := Nat.mul_lt_mul_of_pos_left hx (show 0<s by omega)
  rw [mul_comm s p] at px
  have py := Nat.mul_lt_mul_of_pos_left hy (show 0<p by omega)
  have ps := Nat.odd_iff.mp (op.mul os)
  have ep : (p:Bit) = 1 := by rw [← ZMod.natCast_mod _ 2,Nat.odd_iff.mp op,Nat.cast_one]
  have es : (s:Bit) = 1 := by rw [← ZMod.natCast_mod _ 2,Nat.odd_iff.mp os,Nat.cast_one]
  rw [high_rem (op.mul os),rem_eq label,rem,stepBit]
  split
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have hn : ((s*x+p*y-p*s:ℕ):Bit) = ((s*x+p*y+1:ℕ):Bit) := castParity (by omega)
    rw [hn]
    simp [ep,es]
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [ep,es]

/-- Even nonempty row sums cannot be constant across the available columns,
even after adding arbitrary row and column terms. -/
theorem separate (hp : 2<p) (lt : p+2≤s) (co : p.Coprime s) (ht : Shifts p s t)
    (I : Finset ℕ) (hi : ∀ i ∈ I, Allowed p s t i)
    (big : 1<I.card) (even : Even I.card) (r d : ℕ → Bit) :
    ¬ ∃ z, ∀ y, Allowed s p t y →
       (∑ i ∈ I, (r i+d y+stepBit p s i y))=z := by
  rintro ⟨z,hz⟩
  have ne := card_pos.mp (show 0<I.card by omega)
  let a := I.max' ne
  have mem := I.max'_mem ne
  have pos : 0<a := by
    by_contra! h
    have sub : I ⊆ {0} := fun i h' => mem_singleton.mpr
      (Nat.eq_zero_of_le_zero (le_trans (I.le_max' i h') h))
    have q := card_le_card sub
    rw [card_singleton] at q;omega
  obtain ⟨y,hy,yes⟩ := pivot hp lt co ht (hi a mem) pos
  obtain ⟨b,hb,no⟩ := baseline hp lt ht
  have on : (∑ i ∈ I, stepBit p s i y) = 1 := by
    rw [sum_eq_single a,yes,if_pos le_rfl]
    · intro j hj hn
      have h : j≤a := I.le_max' j hj
      rw [yes,if_neg (by omega)]
    · exact fun h => (h mem).elim
  have off : (∑ i ∈ I, stepBit p s i b) = 0 :=
    sum_eq_zero (fun i h => no i (hi i h).1)
  have e : (I.card:Bit)=0 := by
    rw [← ZMod.natCast_mod _ 2,Nat.even_iff.mp even,Nat.cast_zero]
  have res := (hz y hy).trans (hz b hb).symm
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,e,zero_mul,on,off,add_zero] at res
  have bot := add_left_cancel (res.trans (add_zero _).symm)
  exact one_ne_zero bot

#print axioms separate
#print axioms crt_bit

/-- Every permitted coordinate pair is represented by a genuine inverse
modulo ps. This avoids assuming that the CRT reindexing hits all labels. -/
theorem realize (pp : p.Prime) (sp : s.Prime) (ht : t<p*s) (cw : w.Coprime (p*s))
    (hx : Allowed p s t x) (hy : Allowed s p t y) :
    ∃ u, u<p*s ∧ u.Coprime (p*s) ∧ w*inv (p*s) u+t ≡ s*x+p*y [MOD p*s] := by
  have hm : 1<p*s := pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ sp.pos)
  let v := (s*x+p*y+p*s-t)*inv (p*s) w
  have e : w*v+t ≡ s*x+p*y [MOD p*s] := by
    have g := ((inv_spec hm cw).2.mul_left (s*x+p*y+p*s-t)).add_right t
    rw [mul_one,Nat.sub_add_cancel (by omega),← mul_assoc,mul_comm _ w] at g
    exact g.trans (Nat.add_mod_right _ _)
  have cp : p.Coprime v := by
    rw [pp.coprime_iff_not_dvd]
    intro h
    have h1 := ((Nat.modEq_zero_iff_dvd.mpr (h.mul_left w)).add_right t).symm
    have h2 := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p y)).add_left (s*x)
    apply hx.2
    simpa using ((h1.trans (e.of_dvd (dvd_mul_right p s))).trans h2).symm
  have cs : s.Coprime v := by
    rw [sp.coprime_iff_not_dvd]
    intro h
    have h1 := ((Nat.modEq_zero_iff_dvd.mpr (h.mul_left w)).add_right t).symm
    have h2 := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right s x)).add_right (p*y)
    apply hy.2
    simpa using ((h1.trans (e.of_dvd (dvd_mul_left s p))).trans h2).symm
  let u := inv (p*s) v
  obtain ⟨ul,ue⟩ : u<p*s ∧ u*v ≡ 1 [MOD p*s] := inv_spec hm (cp.mul_left cs).symm
  have cu := Nat.coprime_of_mul_modEq_one v ue
  have iu : inv (p*s) u ≡ v [MOD p*s] :=
    Nat.ModEq.cancel_right_of_coprime cu.symm
      ((inv_spec hm cu).2.trans (by rw [mul_comm v u];exact ue.symm))
  exact ⟨u,ul,cu,((iu.mul_left w).add_right t).trans e⟩

/-- Given the inverse coordinates, the original high bit plus arbitrary
one-coordinate terms has the full rectangle rank (even sums separate). -/
theorem inverse_separate (hp : 2<p) (lt : p+2≤s) (co : p.Coprime s)
    (op : Odd p) (os : Odd s) (ht : Shifts p s t)
    (I : Finset ℕ) (hi : ∀ i ∈ I, Allowed p s t i)
    (big : 1<I.card) (even : Even I.card) (r d : ℕ → Bit)
    (z : ℕ → ℕ → ℕ)
    (coord : ∀ i ∈ I, ∀ y, Allowed s p t y → 2*z i y ≡ s*i+p*y [MOD p*s]) :
    ¬ ∃ c, ∀ y, Allowed s p t y →
        (∑ i ∈ I, (r i+d y+(high (p*s) (z i y):Bit)))=c := by
  rintro ⟨c,hc⟩
  apply separate hp lt co ht I hi big even (fun i => r i+i) (fun y => d y+y)
  refine ⟨c,fun y hy => ?_⟩
  rw [← hc y hy]
  apply sum_congr rfl
  intro i h
  rw [crt_bit op os (hi i h).1 hy.1 (coord i h y hy)]
  ring

#print axioms realize
#print axioms inverse_separate
end FirstPrimes.PairSpan
