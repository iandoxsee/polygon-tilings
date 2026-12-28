import FirstPrimes.ParityIsolation

namespace FirstPrimes.ShortShifts
open FirstPrimes.ParityIsolation FirstPrimes.BinaryPeriod Finset

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] [DecidableEq ι]

def bound (ι : Type) [Fintype ι] := Fintype.card ι ^ Fintype.card ι

theorem close (a b d : ℕ) (h : d*a/n = d*b/n) (_ab : a ≤ b) : d*(b-a) < n := by
  have t := NeZero.pos n
  have r := (Nat.div_lt_iff_lt_mul t).mp (show d*b/n < d*a/n+1 by omega)
  rw [add_mul,one_mul] at r
  have := Nat.div_mul_le_self (d*a) n
  rw [Nat.mul_sub]
  omega

theorem choose_shift (u : ι → ZMod n) (m : 1 < Fintype.card ι) :
    ∃ T : ℕ, 0 < T ∧ T ≤ bound ι ∧
      ∀ i, ∃ v : ℕ, Fintype.card ι * v < n ∧
        ((v:ZMod n) = T*u i ∨ (v:ZMod n) = -(T*u i)) := by
  let d := Fintype.card ι
  let r (j : ℕ) (i : ι) := ((j:ZMod n)*u i).val
  have lt (j : ℕ) (i : ι) : d*r j i/n < d :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by unfold d;omega))
  let box (j : Fin (bound ι+1)) (i : ι) : Fin d := ⟨_,lt j i⟩
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin];exact Nat.lt_succ_self _)
  obtain ⟨a,b,ab,eq⟩ : ∃ a b : Fin (bound ι+1), a < b ∧ box a = box b := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨x,y,h,e⟩
    · exact ⟨y,x,h,e.symm⟩
  refine ⟨b.val-a.val,by omega,by omega,fun i => ?_⟩
  have same : d*r a i/n = d*r b i/n := congrArg Fin.val (congrFun eq i)
  have val (j : ℕ) : (r j i:ZMod n) = (j:ZMod n)*u i := ZMod.natCast_zmod_val _
  rcases le_total (r a i) (r b i) with h|h
  · exact ⟨_,close _ _ _ same h,Or.inl (by rw [Nat.cast_sub h,val,val,Nat.cast_sub ab.le,sub_mul])⟩
  · exact ⟨_,close _ _ _ same.symm h,Or.inr (by rw [Nat.cast_sub h,val,val,Nat.cast_sub ab.le,sub_mul,neg_sub])⟩

omit [NeZero n] in
theorem cancel {g N v b : ℕ} (hg : 0 < g) (eq : g*N = n)
    (h : (v:ZMod n) = ↑(g*b:ℕ) ∨ (v:ZMod n) = -↑(g*b:ℕ)) :
    ∃ w : ℕ, g*w = v ∧ ((w:ZMod N) = b ∨ (w:ZMod N) = -b) := by
  subst n
  have dvd : g ∣ v := by
    rw [← ZMod.natCast_eq_zero_iff]
    let f := ZMod.castHom (show g ∣ g*N from dvd_mul_right g N) (ZMod g)
    rcases h with h | h <;> have e := congrArg f h <;>
      simpa only [map_neg,map_mul,map_natCast,Nat.cast_mul,ZMod.natCast_self,zero_mul,neg_zero] using e
  obtain ⟨w,rfl⟩ := dvd
  refine ⟨w,rfl,?_⟩
  rcases h with h | h
  · exact Or.inl ((ZMod.natCast_eq_natCast_iff ..).mpr
      (Nat.ModEq.mul_left_cancel' hg.ne' ((ZMod.natCast_eq_natCast_iff ..).mp h)))
  · right
    rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,← mul_add,ZMod.natCast_eq_zero_iff] at h
    exact Nat.dvd_of_mul_dvd_mul_left hg h

theorem scale {g N : ℕ} [NeZero N] (eq : g*N=n) (o : Odd g) (b : ℕ) :
    bit (↑(g*b:ℕ):ZMod n) = bit (b:ZMod N) := by
  subst n
  rw [bit,bit,ZMod.val_natCast,ZMod.val_natCast,Nat.mul_mod_mul_left,Nat.cast_mul,natBit o,one_mul]

/-- Robust separation is only needed for small factors of n. -/
theorem independent (a : ι → ℕ) (m : 1 < Fintype.card ι) (o : Odd n)
    (big : bound ι < n) (units : ∀ i, (a i).Coprime n)
    (sep : ∀ g N : ℕ, g*N=n → g ≤ bound ι → ∀ i j,
      (a i:ZMod N) = a j ∨ (a i:ZMod N) = -(a j:ZMod N) → i=j) :
    ¬ ∀ x : ZMod n, ∑ i, bit ((a i:ZMod n)*x) = 0 := by
  intro rel
  let u (i : ι) := ((a i:ZMod n)⁻¹).val
  have uv (i : ι) : (u i:ZMod n) = (a i:ZMod n)⁻¹ := ZMod.natCast_zmod_val _
  obtain ⟨T,pt,bt,h⟩ := choose_shift (n:=n) (fun i => (u i:ZMod n)) m
  let g := T.gcd n
  let N := n/g
  let t := T/g
  have pg : 0 < g := Nat.gcd_pos_of_pos_left n pt
  have gb : g ≤ bound ι := le_trans (Nat.le_of_dvd pt (Nat.gcd_dvd_left _ _)) bt
  have et : g*t=T := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have en : g*N=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hn : 1 < N := by
    apply (Nat.mul_lt_mul_left pg).mp
    rw [mul_one,en];omega
  letI : Fact (1<N) := ⟨hn⟩
  have ut : IsUnit (t:ZMod N) := (ZMod.isUnit_iff_coprime _ _).mpr
    (Nat.coprime_div_gcd_div_gcd pg)
  let b : ZMod N := ↑ut.unit⁻¹
  have ub : IsUnit b := Units.isUnit _
  have etb : b*t=1 := ut.val_inv_mul
  have r (i : ι) : (a i:ZMod N)*u i=1 := by
    have e : (a i:ZMod n)*u i=1 := by
      rw [uv,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (units i))]
    have d : N ∣ n := ⟨g,by rw [mul_comm,en]⟩
    simpa only [map_mul,map_one,map_natCast] using congrArg (ZMod.castHom d (ZMod N)) e
  have ex (i : ι) : ∃ w : ℕ, Fintype.card ι*w<N ∧
      ((a i:ZMod N)*b*w = 1 ∨ (a i:ZMod N)*b*w = -1) := by
    obtain ⟨v,hv,e⟩ := h i
    obtain ⟨w,ew,sw⟩ := cancel (v:=v) (b:=t*u i) pg en (by
      rw [← mul_assoc,et,Nat.cast_mul];exact e)
    have e1 : (a i:ZMod N)*b*(↑(t*u i:ℕ)) = 1 := by
      rw [Nat.cast_mul,show (a i:ZMod N)*b*(t*(u i:ZMod N))=b*t*((a i:ZMod N)*u i) by ring,
        r,etb,one_mul]
    refine ⟨w,?_,?_⟩
    · apply (Nat.mul_lt_mul_left pg).mp
      rw [mul_left_comm,ew,en];exact hv
    · rcases sw with sw|sw
      · exact Or.inl (by rw [sw,e1])
      · exact Or.inr (by rw [sw,mul_neg,e1])
  choose w small val using ex
  have pos (i : ι) : 0 < w i := by
    by_contra! h0
    have := val i
    simp [Nat.eq_zero_of_le_zero h0] at this
  have inj : Function.Injective w := by
    intro i j eq
    have u1 : IsUnit (b*w j) := by
      have y := val j
      rw [mul_assoc] at y
      apply isUnit_of_mul_isUnit_right (x:=(a j:ZMod N))
      rcases y with y|y <;> rw [y] <;> simp
    apply sep g N en gb
    rw [← u1.mul_left_inj (b:=(a i:ZMod N)) (c:=(a j:ZMod N)),
      ← u1.mul_left_inj (b:=(a i:ZMod N)) (c:=-(a j:ZMod N)),neg_mul,← mul_assoc,← mul_assoc]
    have y := val i
    rw [eq] at y
    rcases y with y|y <;> rcases val j with z|z <;> simp [y,z]
  have lt : ∑ i, w i < N := by
    have e := sum_lt_sum_of_nonempty (s:=univ) (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)))
      (fun i _ => small i)
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at e
    exact (Nat.mul_lt_mul_left (by omega : 0 < Fintype.card ι)).mp e
  apply signed (n:=N) (Odd.of_dvd_nat o ⟨g,by rw [mul_comm,en]⟩) w pos inj univ
    (by simpa) lt (fun i => (a i:ZMod N)*b) val
  intro x
  rw [← rel (↑(g*(b*x).val:ℕ))]
  apply sum_congr rfl
  intro i _
  have sc := scale en (Odd.of_dvd_nat o ⟨N,en.symm⟩) (a i * (b*x).val)
  rw [Nat.cast_mul (a i) (b*x).val,ZMod.natCast_zmod_val,mul_left_comm g (a i),
    Nat.cast_mul (a i)] at sc
  rw [mul_assoc]
  exact sc.symm

end FirstPrimes.ShortShifts
