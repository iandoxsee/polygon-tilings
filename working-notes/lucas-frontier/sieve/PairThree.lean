import PairDual

/-! For the cofactor 3s every odd mixture in a family with residue fixed
modulo s selects exactly one label. The larger-prime affine test therefore
decides ordinary feasibility at the cutoff in question. -/
namespace FirstPrimes.PairSpan.Affine
open Finset
variable {p s a d : ℕ} {F : Finset ℕ}

/-- Odd affine combinations of at most two targets are singletons. -/
theorem small_iff (sz : F.card ≤ 2) :
    Feasible p s a F ↔ ∃ l ∈ F, ∃ X, Fits p s a l X := by
  constructor
  · rintro ⟨X,L,total,e⟩
    let I := F.filter fun i => L i=1
    have eq (i : ℕ) : L i = if L i=1 then 1 else 0 := by
      exact (show ∀ b : Bit, b = if b=1 then 1 else 0 by decide) (L i)
    have odd : (I.card : Bit) = 1 := by
      rw [← total]
      exact (sum_boole (fun i => L i=1) F).symm.trans
        (sum_congr rfl (fun i _ => (eq i).symm))
    have bound : I.card ≤ 2 := (card_le_card (filter_subset _ _)).trans sz
    have size : I.card=1 := by
      rcases (show I.card=0 ∨ I.card=1 ∨ I.card=2 by omega) with h|h|h
      · rw [h,Nat.cast_zero] at odd
        exact (zero_ne_one odd).elim
      · exact h
      · rw [h] at odd
        exact (show ((2:ℕ):Bit) ≠ 1 by decide) odd |>.elim
    obtain ⟨l,hl⟩ := card_eq_one.mp size
    have mem : l ∈ I := by rw [hl];exact mem_singleton_self _
    refine ⟨l,(mem_filter.mp mem).1,X,fun t ht => ?_⟩
    have f := e t ht
    rw [locations,sum_filter] at f
    rw [f]
    calc
      _ = ∑ i ∈ I, (target p s i t : Bit) := by
        unfold I
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        conv_lhs => rw [eq i,mul_ite,mul_one,mul_zero]
      _ = _ := by rw [hl,sum_singleton]
  · rintro ⟨l,hl,X,h⟩
    exact feasible_of_fit h hl

/-- Holding the inverse residue modulo s fixed leaves at most p−1 labels,
since the residue of the cofactor label modulo p determines it by CRT. -/
theorem family_size (hp : 1<p) (hs : 1<s) (co : p.Coprime s) :
    (family p s s d).card ≤ p-1 := by
  have hm : 1<p*s := hp.trans_le (Nat.le_mul_of_pos_right p (by omega : 0<s))
  have le : (family p s s d).card ≤ ((range p).erase 0).card := by
    apply card_le_card_of_injOn (fun l => l%p)
    · intro i hi
      obtain ⟨_,_,ci,_⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨nonzero_res hp (ci.of_dvd_right (dvd_mul_right p s)),
        mem_range.mpr (Nat.mod_lt _ (by omega : 0<p))⟩
    · intro i hi l hl ei
      obtain ⟨bi,_,ci,di⟩ := mem_filter.mp hi
      obtain ⟨bl,_,cl,dl⟩ := mem_filter.mp hl
      have ii := (inv_spec hm ci).2.of_dvd (dvd_mul_left s p)
      have ll := (inv_spec hm cl).2.of_dvd (dvd_mul_left s p)
      have invs : inv (p*s) i ≡ inv (p*s) l [MOD s] := di.trans dl.symm
      have unit := (Recognition.coInv hm ci).of_dvd_right (dvd_mul_left s p)
      have same : i ≡ l [MOD s] :=
        Nat.ModEq.cancel_left_of_coprime unit.symm
          (ii.trans ((invs.mul_right l).trans ll).symm)
      exact ((Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨ei,same⟩).eq_of_lt_of_lt
        (mem_range.mp bi) (mem_range.mp bl)
  rwa [card_erase_of_mem (mem_range.mpr (by omega : 0<p)),card_range] at le

theorem three_iff (hs : 1<s) (co : Nat.Coprime 3 s) :
    Survives 3 s a s ↔
      ∃ l, 0<l ∧ l<3*s ∧ l.Coprime (3*s) ∧ ∃ X, Fits 3 s a l X := by
  constructor
  · rintro ⟨d,_,_,f⟩
    obtain ⟨l,hl,X,h⟩ := (small_iff (family_size (by decide : 1<3) hs co)).mp f
    obtain ⟨lt,lo,cl,_⟩ := mem_filter.mp hl
    exact ⟨l,lo,mem_range.mp lt,cl,X,h⟩
  · rintro ⟨l,lo,lt,cl,X,h⟩
    exact survives_of_fit h lo lt cl hs (dvd_mul_left s 3)

/-- When s is a prime greater than three, blocking one direction is
equivalent to excluding all ordinary labels. There is no cutoff bound. -/
theorem three_cross_iff (sp : s.Prime) (lt : 3<s) :
    (Blocked 3 s a 3 ∨ Blocked 3 s a s) ↔
    ∀ l, 0<l → l<3*s → l.Coprime (3*s) → ∀ X, ¬ Fits 3 s a l X := by
  have co : Nat.Coprime 3 s := (sp.coprime_iff_not_dvd.mpr
    (fun dv => (not_le.mpr lt) (Nat.le_of_dvd (by decide : 0<3) dv))).symm
  constructor
  · intro block l lo hl cl X
    exact no_ordinary (by decide) sp.one_lt block lo hl cl X
  · intro h
    right
    rw [blocked_iff,three_iff sp.one_lt co]
    rintro ⟨l,lo,hl,cl,X,fit⟩
    exact h l lo hl cl X fit

#print axioms three_iff
#print axioms three_cross_iff
end FirstPrimes.PairSpan.Affine
