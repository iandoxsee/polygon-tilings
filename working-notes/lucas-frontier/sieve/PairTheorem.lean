import PairInverse
import PairRange
import Mathlib.Data.Nat.Squarefree

/-! The simultaneous paired comparisons are impossible throughout the range.
There is no bound on h, q, the cutoff, or the lifts. -/
namespace FirstPrimes.PairSpan
open Finset
variable {h q d m L p s u v t : ℕ} {neg : Bool}

def label (neg : Bool) (m L : ℕ) :=
  if L=1 then (if neg then 0 else m) else L%m

theorem labels (hm : 1<m) (co : L.Coprime m) :
    label neg m L ≤ m ∧ code m (label neg m L) = true := by
  by_cases e : L=1
  · cases neg <;> simp [label,e,code]
  · have c : (L%m).gcd m=1 :=
      (show L%m ≡ L [MOD m] from Nat.mod_mod _ _).gcd_eq.trans co
    simp [label,e,code,c,(Nat.mod_lt L (by omega : 0<m)).le]

theorem unit_q (ph : Phase h q) (dv : v ∣ h) : v.Coprime q :=
  (Nat.coprime_of_mul_modEq_one q (square ph dv)).symm

theorem reduce_piece (ph : Phase h q) (sg : Sign neg q h) (hq : 2<q)
    (oh : Odd h) (sf : Squarefree h) (eh : h=L*m) (hm : 1<m)
    (dm : d ∣ m) (vd : v ∣ d) (hv : 1<v)
    (cu : u.Coprime d) (ht : 1+t*q ≡ u [MOD d]) :
    rawPair v q (h/d) t = (piece m (label neg m L) d u v:Bit) := by
  have mh : m ∣ h := eh.symm ▸ dvd_mul_left m L
  have dh := dm.trans mh
  have vh := vd.trans dh
  have bd := Nat.div_mul_cancel dh
  have cq := unit_q ph vh
  have cb := (Nat.coprime_of_squarefree_mul (by rw [bd];exact sf :
    Squarefree (h/d*d))).of_dvd_right vd
  have ob := oh.of_dvd_nat (show h/d ∣ h from ⟨d,bd.symm⟩)
  have ov := oh.of_dvd_nat vh
  have sg' := sg.restrict (show h/d*v ∣ h from
    (Nat.mul_dvd_mul_left (h/d) vd).trans (dvd_of_eq bd))
  have col := Nat.coprime_of_squarefree_mul (show Squarefree (L*m) from eh ▸ sf)
  have ml := Nat.mod_lt L (show 0<m by omega)
  have nz := nonzero_res hm col
  have hp : 0<h := by obtain ⟨i,hi⟩ := oh;omega
  have dd := Nat.le_of_dvd (show 0<m by omega) dm
  have mm := Nat.le_of_dvd hp mh
  have e : h/d=(m/d)*L := by rw [eh,Nat.mul_div_assoc L dm,mul_comm]
  have alt : (label neg m L == 0 || label neg m L == m) = decide (L=1) := by
    by_cases a : L=1
    · cases neg <;> simp [label,a]
    · simp [label,a,nz,ml.ne]
  unfold piece
  rw [alt]
  split
  · rename_i hx
    simp at hx
    obtain ⟨rflL,rflD⟩ := hx
    subst L d
    rw [one_mul] at eh
    rw [eh,Nat.div_self (by omega : 0<m)]
    rw [eh] at sg
    rw [exceptional (sg.restrict vd) hq hv ov cq (cu.of_dvd_right vd) (ht.of_dvd vd)]
    cases neg <;> simp [label,show m≠0 by omega]
  · rename_i hx
    have big : 1<h/d := by
      by_contra! he
      rcases (show h/d=0 ∨ h/d=1 by omega) with e'|e'
      · rw [e',zero_mul] at bd;omega
      · rw [e',one_mul] at bd
        have a : L=1 := Nat.mul_right_cancel (by omega : 0<m) (by rw [← eh,one_mul];omega)
        exact hx (by simp [a,show d=m by omega])
    apply ordinary sg' hq hv ob ov cq cb (cu.of_dvd_right vd) (ht.of_dvd vd) big
    rw [e]
    apply Nat.ModEq.mul_left
    by_cases a : L=1
    · simp [a,Nat.ModEq]
    · simp only [a,decide_false,Bool.false_eq_true,↓reduceIte,label]
      exact (show L ≡ L%m [MOD m] from (Nat.mod_mod _ _).symm).of_dvd (vd.trans dm)

/-- The sum of inverse pairs over the divisors of d, for d = p, s or p*s. -/
def reference (h q p s d t : ℕ) : Bit :=
  let f := fun v => rawPair v q (h/d) t
  f 1 + if d=p*s then f p + f s + f (p*s) else f d

/-- Simultaneous comparisons at one common cutoff k. Each level and unit
may use its own even lift. -/
def Comparisons (h q p s k : ℕ) : Prop :=
  ∀ d, (d=p ∨ d=s ∨ d=p*s) → ∀ u, 1<u → u<d → u.Coprime d →
    ∃ t, t%2=0 ∧ 1+t*q ≡ u [MOD d] ∧
      ∑ i ∈ range (k+1), raw h q d t i = reference h q p s d t

theorem comparison_of_check (hp : 1<p) (hs : 1<s) (yes : check p s=true)
    (oh : Odd h) (sf : Squarefree h) (mh : p*s ∣ h)
    (hq : 2<q) (ph : Phase h q) (k : ℕ) : ¬ Comparisons h q p s k := by
  intro H
  have hm : 1<p*s := hp.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have mp : 0<p*s := by omega
  have sign : ∃ neg, Sign neg q h := by
    rcases direction ph (dvd_refl h) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨neg,sg⟩ := sign
  let L := h/(p*s)
  have eh : h=L*(p*s) := (Nat.div_mul_cancel mh).symm
  have cop := Nat.coprime_of_squarefree_mul (show Squarefree (L*(p*s)) from eh ▸ sf)
  obtain ⟨hl,hc⟩ := labels (neg:=neg) hm cop
  apply excluded_of_check yes (Nat.mod_lt (k/q) mp) hl hc (counts h q k (p*s))
  rintro ⟨d,u⟩ hmem
  simp [tests] at hmem
  have props : (d=p ∨ d=s ∨ d=p*s) ∧ d ∣ p*s ∧ 1<d ∧ 1<u ∧ u<d ∧ u.Coprime d := by
    rcases hmem with ⟨⟨lt,gt,co⟩,rfl⟩|⟨⟨lt,gt,co⟩,rfl⟩|⟨⟨lt,gt,co⟩,rfl⟩
    · exact ⟨.inl rfl,dvd_mul_right _ _,hp,gt,lt,co⟩
    · exact ⟨.inr (.inl rfl),dvd_mul_left _ _,hs,gt,lt,co⟩
    · exact ⟨.inr (.inr rfl),dvd_refl _,hm,gt,lt,co⟩
  obtain ⟨level,dm,hd,hu,lt,co⟩ := props
  obtain ⟨t,te,ht,comp⟩ := H d level u hu lt co
  rw [← common_counts ph (by omega) mp mh hd dm (oh.of_dvd_nat (dm.trans mh)) hu co te ht k,comp]
  have dd := Nat.div_mul_cancel (dm.trans mh)
  have cq := unit_q ph (show h/d ∣ h from ⟨d,dd.symm⟩)
  simp only [reference,one_pair hq cq,zero_add]
  have part (v : ℕ) (vd : v ∣ d) (hv : 1<v) :=
    reduce_piece ph sg hq oh sf eh hm dm vd hv co ht
  by_cases ed : d=p*s
  · subst d
    simp only [target,beq_iff_eq,↓reduceIte,Nat.cast_add]
    rw [part p (dvd_mul_right _ _) hp,part s (dvd_mul_left _ _) hs,part (p*s) (dvd_refl _) hm]
  · simp only [target,beq_iff_eq,ed,↓reduceIte]
    exact part d (dvd_refl _) hd

theorem comparisons_impossible (eligiblePair : eligible p s)
    (oh : Odd h) (sf : Squarefree h) (mh : p*s ∣ h)
    (hq : 2<q) (ph : Phase h q) (k : ℕ) : ¬ Comparisons h q p s k :=
  comparison_of_check eligiblePair.1.one_lt eligiblePair.2.1.one_lt
    (verified eligiblePair) oh sf mh hq ph k

#print axioms comparison_of_check
#print axioms comparisons_impossible
end FirstPrimes.PairSpan
