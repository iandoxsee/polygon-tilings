import SquarefreeFrontier
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace Granville
open LayerPrimitive ExceptionAudit Polynomial Finset
noncomputable section
variable {P Q : ℤ} {a b : ℂ} {n : ℕ}


namespace OldBound
def piece (a b : ℂ) (d : ℕ) := ∏ ζ ∈ primitiveRoots d ℂ, (a - ζ*b)

lemma piece_eval (hn : 0<n) (hb : b ≠ 0) :
    piece a b n = eval (a/b) (cyclotomic n ℂ) * b^n.totient := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn.ne'),
    eval_prod, ← Complex.card_primitiveRoots n, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro ζ _
  simp only [eval_sub, eval_X, eval_C,sub_mul,div_mul_cancel₀ a hb]

lemma sum_piece (hp : Admissible P Q) (hn : 0<n)
    (hs : (P:ℂ) = a+b) (hq : (Q:ℂ) = a*b) :
    (U P Q n : ℂ) = ∏ d ∈ n.divisors.erase 1, piece a b d := by
  have hb : b ≠ 0 := by
    intro e
    have : (Q:ℂ) = 0 := by rw [hq,e,mul_zero]
    exact hp.2.1 (by exact_mod_cast this)
  have hab : a-b ≠ 0 := by
    intro e
    have : ((P^2-4*Q:ℤ):ℂ) = 0 := by
      push_cast
      rw [hs,hq,sub_eq_zero.mp e]
      ring
    exact hp.2.2.2.1 (by exact_mod_cast this)
  have e : piece a b 1 = a-b := by
    rw [piece_eval (by decide) hb,cyclotomic_one]
    simp [sub_mul,div_mul_cancel₀ a hb]
  apply mul_left_cancel₀ hab
  rw [LucasContact.binet a b hs hq,← e,
    mul_prod_erase _ _ (Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩)]
  have eq : (∏ d ∈ n.divisors, piece a b d) =
      ∏ d ∈ n.divisors, eval (a/b) (cyclotomic d ℂ) * b^d.totient := by
    apply prod_congr rfl
    intro d hd
    exact piece_eval (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn) hb
  rw [eq,prod_mul_distrib, ← eval_prod,prod_cyclotomic_eq_X_pow_sub_one hn,
    Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
  simp [div_pow,sub_mul,div_mul_cancel₀ _ (pow_ne_zero n hb)]

lemma root_integral (hs : (P:ℂ) = a+b) (hq : (Q:ℂ) = a*b) :
    IsIntegral ℤ a := by
  refine ⟨X^2 + (C Q - C P * X), monic_X_pow_add ?_, ?_⟩
  · refine lt_of_le_of_lt (degree_sub_le _ _) ?_
    refine max_lt (lt_of_le_of_lt degree_C_le (by norm_num)) ?_
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    rw [degree_X]
    exact lt_of_le_of_lt (add_le_add_left degree_C_le _) (by norm_num)
  simp only [eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,algebraMap_int_eq,Int.coe_castRingHom,hs,hq]
  ring

lemma int_div (z : ℂ) (iz : IsIntegral ℤ z)
    (x y : ℤ) (nx : x ≠ 0) (h : (x:ℂ) = z*y) : ∃ k : ℤ, (k:ℂ) = z := by
  have ny : (y:ℂ) ≠ 0 := by
    intro e
    rw [e,mul_zero] at h
    exact nx (by exact_mod_cast h)
  have eq : algebraMap ℚ ℂ ((x:ℚ)/y) = z := by
    simp only [map_div₀,map_intCast]
    exact (div_eq_iff ny).mpr h
  have ir : IsIntegral ℤ ((x:ℚ)/y) := by
    rw [← isIntegral_algebraMap_iff (B:=ℂ),eq]
    exact iz
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ir
  refine ⟨k,?_⟩
  rw [← eq,← hk]
  simp

lemma piece_int (hp : Admissible P Q) (hs : (P:ℂ) = a+b) (hq : (Q:ℂ) = a*b)
    (hn : 1<n) : ∃ k : ℤ, (k:ℂ) = piece a b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have pos : 0<n := by omega
    have iz : IsIntegral ℤ (piece a b n) := by
      apply IsIntegral.prod
      intro ζ hζ
      exact (root_integral hs hq).sub (((mem_primitiveRoots pos).mp hζ).isIntegral pos |>.mul
        (root_integral (hs.trans (add_comm ..)) (hq.trans (mul_comm ..))))
    let S := (n.divisors.erase 1).erase n
    have prev (d : ℕ) (hd : d ∈ S) : ∃ k : ℤ, (k:ℂ) = piece a b d := by
      obtain ⟨ne,hd⟩ := mem_erase.mp hd
      obtain ⟨no,hd⟩ := mem_erase.mp hd
      have dvd := (Nat.mem_divisors.mp hd).1
      have := Nat.pos_of_dvd_of_pos dvd pos
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd pos dvd) ne) (by omega)
    choose! k hk using prev
    apply int_div _ iz (U P Q n) (∏ d ∈ S, k d) (hp.2.2.2.2 _ pos)
    rw [sum_piece hp pos hs hq,Int.cast_prod]
    conv_lhs =>
      rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨hn.ne',Nat.mem_divisors.mpr ⟨dvd_refl n,pos.ne'⟩⟩)]
    exact congrArg (piece a b n * ·) (prod_congr rfl fun d hd => (hk d hd).symm)

lemma piece_bound (hn : 0<n) (H : ℝ) (ha : ‖a‖ ≤ H) (hb : ‖b‖ ≤ H) :
    ‖piece a b n‖ ≤ (2*H)^n.totient := by
  rw [piece,norm_prod,← Complex.card_primitiveRoots,← prod_const]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro ζ hζ
  have eq := ((mem_primitiveRoots hn).mp hζ).norm'_eq_one hn.ne'
  apply (norm_sub_le _ _).trans
  rw [norm_mul,eq,one_mul,two_mul]
  exact add_le_add ha hb

lemma norm_int (x : ℤ) : ‖(x:ℂ)‖ = (x.natAbs:ℝ) := by
  rw [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]

/-- Integer factorization of the sequence with a sharp bound on each layer. -/
lemma integer_layers (hp : Admissible P Q) (a b : ℂ)
    (hs : (P:ℂ) = a+b) (hq : (Q:ℂ) = a*b) (H : ℝ) (ha : ‖a‖ ≤ H) (hb : ‖b‖ ≤ H) :
    ∃ f : ℕ → ℕ, (∀ n : ℕ, 0<n →
      (U P Q n).natAbs = ∏ d ∈ n.divisors.erase 1, f d) ∧
      (∀ n : ℕ, 1<n → (f n:ℝ) ≤ (2*H)^n.totient) := by
  choose! k hk using (fun n => piece_int (n:=n) hp hs hq)
  refine ⟨fun d => (k d).natAbs,?_,?_⟩
  · intro n hn
    apply Nat.cast_injective (R:=ℝ)
    rw [← norm_int,sum_piece hp hn hs hq,norm_prod,Nat.cast_prod]
    apply prod_congr rfl
    intro d hd
    obtain ⟨ne,hd⟩ := mem_erase.mp hd
    have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn
    rw [← hk d (by omega),norm_int]
  intro n hn
  rw [← norm_int,hk n hn]
  exact piece_bound (by omega) H ha hb

lemma old_le_prod (hp : Admissible P Q) (hn : 0<n) (f : ℕ → ℕ)
    (hf : ∀ n : ℕ, 0<n → (U P Q n).natAbs = ∏ d ∈ n.divisors.erase 1, f d) :
    old P Q n (factors n) ≤ ∏ d ∈ (n.divisors.erase 1).erase n, f d := by
  have pos : 0 < ∏ d ∈ (n.divisors.erase 1).erase n, f d := by
    have h := Int.natAbs_pos.mpr (hp.2.2.2.2 n hn)
    rw [hf n hn] at h
    exact Nat.pos_of_dvd_of_pos (prod_dvd_prod_of_subset _ _ f (erase_subset _ _)) h
  apply Nat.le_of_dvd pos
  suffices ∀ s : List ℕ, (∀ q ∈ s, 1<q ∧ q ∣ n) →
      old P Q n s ∣ ∏ d ∈ (n.divisors.erase 1).erase n, f d by
    apply this
    intro q hq
    obtain ⟨r,pn⟩ := (factors_complete hn q).mp hq
    exact ⟨r.1,pn⟩
  intro s
  induction s with
  | nil => simp [old]
  | cons q s ih =>
    intro hs
    obtain ⟨l,dvd⟩ := hs q (by simp)
    have posq : 0 < n/q := Nat.div_pos (Nat.le_of_dvd hn dvd) (by omega)
    rw [old,hf _ posq]
    apply Nat.lcm_dvd _ (ih (fun r hr => hs r (by simp [hr])))
    apply prod_dvd_prod_of_subset
    intro d hd
    obtain ⟨ne,hd⟩ := mem_erase.mp hd
    have lt := lt_of_le_of_lt (Nat.le_of_dvd posq (Nat.mem_divisors.mp hd).1)
      (Nat.div_lt_self hn l)
    exact mem_erase.mpr ⟨lt.ne,mem_erase.mpr ⟨ne,
      Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd dvd) hd⟩⟩

lemma tot (hn : 1<n) :
    (∑ d ∈ (n.divisors.erase 1).erase n, d.totient) = n - n.totient - 1 := by
  have pos : n ≠ 0 := by omega
  have hm : n ∈ n.divisors.erase 1 :=
    mem_erase.mpr ⟨hn.ne',Nat.mem_divisors.mpr ⟨dvd_refl _,pos⟩⟩
  have h := sum_erase_add _ Nat.totient hm
  have g := sum_erase_add _ Nat.totient (Nat.mem_divisors.mpr ⟨one_dvd _,pos⟩)
  rw [Nat.sum_totient,Nat.totient_one] at g
  omega
end OldBound

open OldBound

theorem old_bound_general (hp : Admissible P Q) (hn : 1<n) (a b : ℂ)
    (hs : (P:ℂ) = a+b) (hq : (Q:ℂ) = a*b) (H : ℝ) (ha : ‖a‖ ≤ H) (hb : ‖b‖ ≤ H) :
    (old P Q n (factors n):ℝ) ≤ (2*H)^(n - n.totient - 1) := by
  obtain ⟨f,hf,bd⟩ := integer_layers hp a b hs hq H ha hb
  have pos : 0 < n := by omega
  refine (Nat.cast_le.mpr (old_le_prod hp pos f hf)).trans ?_
  rw [Nat.cast_prod,← tot hn,← prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro d hd
  obtain ⟨ne,hd⟩ := mem_erase.mp (mem_erase.mp hd).2
  have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 pos
  exact bd d (by omega)

theorem old_bound (hp : Admissible P Q) (hn : 30<n) (a b : ℂ)
    (hs : (P:ℂ) = a+b) (hq : (Q:ℂ) = a*b) (H : ℝ) (_h1 : 1 ≤ H)
    (ha : ‖a‖ ≤ H) (hb : ‖b‖ ≤ H) :
    (old P Q n (factors n):ℝ) ≤ (2*H)^(n - n.totient - 1) :=
  old_bound_general hp (by omega) a b hs hq H ha hb

#print axioms old_bound
end
end Granville
