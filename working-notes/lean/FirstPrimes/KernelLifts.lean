import FirstPrimes.UnitPeel

namespace FirstPrimes.KernelLifts
open FirstPrimes.PrimeInversion FirstPrimes.UnitPeel Finset

variable {p : ℕ} [Fact p.Prime]

def tau (e : ℕ) (i : Fin (p/2)) := (i.val+1)^(p^e)

omit [Fact p.Prime] in
theorem small (i : Fin (p/2)) : i.val+1 < p := by omega

theorem good (i : Fin (p/2)) : (i.val+1).Coprime p :=
  Nat.coprime_comm.mp ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun d => (small i).not_ge (Nat.le_of_dvd (by omega) d)))

theorem fixed {M : Type} [Monoid M] (x : M) (e : ℕ) (hx : x^(p-1)=1) :
    x^(p^e) = x := by
  have r := (Fact.out : p.Prime).pos
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,pow_mul,ih]
    conv_lhs => rhs;rw [← Nat.sub_add_cancel r]
    rw [pow_succ,hx,one_mul]

theorem residue (i : Fin (p/2)) (e : ℕ) : (tau e i:ZMod p) = ↑(i.val+1:ℕ) := by
  rw [tau,Nat.cast_pow]
  exact fixed _ e (ZMod.pow_card_sub_one_eq_one
    ((ZMod.isUnit_iff_coprime _ _).mpr (good i)).ne_zero)

theorem root (i : Fin (p/2)) (e : ℕ) : (tau e i:ZMod (p^(e+1)))^(p-1) = 1 := by
  have u := (ZMod.isUnit_iff_coprime _ _).mpr ((good i).pow_right (e+1))
  rw [tau,Nat.cast_pow,← pow_mul]
  have r := ZMod.pow_totient u.unit
  rw [Nat.totient_prime_pow (Fact.out : p.Prime) (by omega),Nat.add_sub_cancel] at r
  exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val r)

theorem reduce (i : Fin (p/2)) (e : ℕ) :
    (tau (e+1) i:ZMod (p^(e+1))) = tau e i := by
  rw [tau,tau,Nat.cast_pow,Nat.cast_pow]
  conv_lhs => rhs; rw [pow_succ' p e]
  rw [pow_mul]
  have t := lift_power p (↑((i.val+1)^p:ℕ)) (↑(i.val+1:ℕ))
    (by simp only [Int.cast_pow,Int.cast_natCast,Nat.cast_pow,ZMod.pow_card]) e
  simpa only [Int.cast_pow,Int.cast_natCast,Nat.cast_pow] using t

theorem separate (op : Odd p) {i j : Fin (p/2)} {e : ℕ}
    (eq : (tau e i:ZMod p) = tau e j ∨ (tau e i:ZMod p) = -(tau e j:ZMod p)) : i=j := by
  rw [residue,residue] at eq
  have h := small i
  have k := small j
  obtain ⟨a,ha⟩ := op
  rcases eq with eq|eq
  · have t := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt h,ZMod.val_natCast_of_lt k] at t
    exact Fin.ext (by omega)
  · rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,ZMod.natCast_eq_zero_iff] at eq
    have := Nat.le_of_dvd (by omega) eq
    omega

theorem cover (op : Odd p) (e : ℕ) (x : (ZMod (p^(e+1)))ˣ) (hx : x^(p-1) = 1) :
    ∃ i : Fin (p/2), (tau e i:ZMod (p^(e+1))) = x.val ∨
      (tau e i:ZMod (p^(e+1))) = -x.val := by
  let r := ZMod.castHom (dvd_pow_self p (by omega : e+1≠0)) (ZMod p)
  have hp := (Fact.out : p.Prime).one_lt
  have ex (z : (ZMod (p^(e+1)))ˣ) (le : 2*(r z.val).val < p)
      (h : z^(p-1)=1) : ∃ i : Fin (p/2), (tau e i:ZMod (p^(e+1)))=z.val := by
    have nz : (r z.val).val ≠ 0 := fun he => (z.isUnit.map r).ne_zero ((ZMod.val_eq_zero _).mp he)
    let i : Fin (p/2) := ⟨(r z.val).val-1,by omega⟩
    have u : i.val+1 = (r z.val).val := by unfold i;dsimp;omega
    have v : (↑(i.val+1:ℕ):ZMod p) = ↑z.val.val := by
      rw [u,ZMod.natCast_zmod_val,← map_natCast r,ZMod.natCast_zmod_val]
    have t := lift_power p (↑(i.val+1:ℕ)) (↑z.val.val) (by simpa only [Int.cast_natCast] using v) e
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at t
    refine ⟨i,?_⟩
    rw [tau,Nat.cast_pow,t,← Units.val_pow_eq_pow_val,fixed z e h]
  by_cases le : 2*(r x.val).val < p
  · obtain ⟨i,r⟩ := ex x le hx
    exact ⟨i,Or.inl r⟩
  · have ev : Even (p-1) := by obtain ⟨w,hw⟩ := op;exact ⟨w,by omega⟩
    have l : 2*(r (-x).val).val < p := by
      letI : NeZero (r x.val) := ⟨(x.isUnit.map r).ne_zero⟩
      rw [Units.val_neg,map_neg,ZMod.val_neg_of_ne_zero]
      obtain ⟨a,ha⟩ := op;omega
    obtain ⟨i,r⟩ := ex (-x) l (by rw [ev.neg_pow,hx])
    exact ⟨i,Or.inr r⟩

open FirstPrimes.BinaryPeriod
theorem reindex (op : Odd p) (e : ℕ) (f : ZMod (p^(e+1)) → F) (symm : ∀ x, f (-x)=f x) :
    ∑ i : Fin (p/2), f (tau e i) = ∑ x ∈ ker p e, f x.val := by
  have hp := (Fact.out : p.Prime).one_lt
  letI : Fact (1<p^(e+1)) := ⟨one_lt_pow₀ hp (by omega)⟩
  have ev : Even (p-1) := by obtain ⟨w,hw⟩ := op;exact ⟨w,by omega⟩
  have ex (i : Fin (p/2)) : ∃ z ∈ ker p e, (tau e i:ZMod (p^(e+1))) = z.val ∨
      (tau e i:ZMod (p^(e+1))) = -z.val := by
    have ut := (ZMod.isUnit_iff_coprime _ _).mpr (((good i).pow_left (p^e)).pow_right (e+1))
    have ht : ut.unit^(p-1)=1 := Units.ext (by rw [Units.val_pow_eq_pow_val];exact root i e)
    by_cases h : ut.unit ∈ reps (p^(e+1))
    · exact ⟨_,mem_filter.mpr ⟨h,ht⟩,Or.inl rfl⟩
    · exact ⟨-ut.unit,mem_filter.mpr ⟨(opp op.pow _).mpr h,by rw [ev.neg_pow,ht]⟩,
        Or.inr (by rw [Units.val_neg,neg_neg];rfl)⟩
  choose z hz ez using ex
  have pair (i : Fin (p/2)) (x : (ZMod (p^(e+1)))ˣ)
      (u : (tau e i:ZMod (p^(e+1)))=x.val ∨ (tau e i:ZMod (p^(e+1)))= -x.val)
      (hx : x ∈ ker p e) : z i=x := by
    have a : z i=x ∨ z i= -x := by
      rcases ez i with h|h <;> rcases u with k|k
      · exact Or.inl (Units.ext (h.symm.trans k))
      · exact Or.inr (Units.ext (h.symm.trans k))
      · exact Or.inr (Units.ext (by rw [Units.val_neg,← k,h,neg_neg]))
      · exact Or.inl (Units.ext (neg_injective (h.symm.trans k)))
    exact a.resolve_right fun eq =>
      (opp op.pow x).mp (eq ▸ (mem_filter.mp (hz i)).1) (mem_filter.mp hx).1
  refine sum_bij (fun i _ => z i) (fun i _ => hz i) ?_ ?_ ?_
  · intro i _ j _ h
    change z i=z j at h
    apply separate (e:=e) op
    let r := ZMod.castHom (dvd_pow_self p (by omega : e+1≠0)) (ZMod p)
    have a := ez i
    rw [h] at a
    have red (k : Fin (p/2)) := map_natCast r (tau e k)
    rw [← red i,← red j]
    rcases a with a|a <;> rcases ez j with b|b <;> simp [a,b]
  · intro x hx
    obtain ⟨i,hi⟩ := cover op e x (mem_filter.mp hx).2
    exact ⟨i,mem_univ _,pair i x hi hx⟩
  · intro i _
    rcases ez i with h|h <;> simp [h,symm]

theorem all_residues {ds : Finset ℕ} {b : ℕ} (op : Odd p) (hb : 0 < b)
    (iv : (2:ZMod p)^b = -1) (ud : ∀ i ∈ ds, i.Coprime p) (law : Law p ds)
    (e y : ℕ) :
    ∑ i : Fin (p/2), ∑ j ∈ ds, h (↑(tau e i*j*y:ℕ):ZMod (p^(e+1))) = 0 := by
  have unit (e y : ℕ) (cy : y.Coprime p) :
      ∑ i : Fin (p/2), ∑ j ∈ ds, h (↑(tau e i*j*y:ℕ):ZMod (p^(e+1))) = 0 := by
    let f (x : ZMod (p^(e+1))) := ∑ j ∈ ds, h ((j:ZMod (p^(e+1)))*((y:ZMod (p^(e+1)))*x))
    have sn (x : ZMod (p^(e+1))) : f (-x) = f x := by
      simp only [f,mul_neg,h,DoubleCorr.negative op.pow,Int.cast_neg,CharTwo.neg_eq]
    rw [← linear op hb iv ud law e y cy,← reindex op e f sn]
    unfold f
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    congr 1
    push_cast;ring
  induction e generalizing y with
  | zero =>
    by_cases cy : y.Coprime p
    · exact unit _ _ cy
    rw [Nat.coprime_comm,(Fact.out : p.Prime).coprime_iff_not_dvd,not_not] at cy
    obtain ⟨w,rfl⟩ := cy
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    rw [show (↑(tau 0 i*j*(p*w):ℕ):ZMod (p^(0+1)))=0 by
      rw [ZMod.natCast_eq_zero_iff,pow_one];exact dvd_mul_of_dvd_right (dvd_mul_right p w) _]
    simp [h,DoubleCorr.H]
  | succ e ih =>
    by_cases cy : y.Coprime p
    · exact unit _ _ cy
    rw [Nat.coprime_comm,(Fact.out : p.Prime).coprime_iff_not_dvd,not_not] at cy
    obtain ⟨w,rfl⟩ := cy
    rw [← ih w]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm _ p w,scaled op (pow_succ' p (e+1)).symm,
      Nat.cast_mul,Nat.cast_mul,reduce,← Nat.cast_mul,← Nat.cast_mul,mul_assoc]

end FirstPrimes.KernelLifts
