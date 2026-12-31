import SquareCriterion

/-! A witness fails exactly when the last term participates in a square
relation. Terms at proper divisors suffice. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitReturn
open Finset FirstPrimes.Lucas FirstPrimes.CycloOrder FirstPrimes.CyclotomicValuation
open FirstPrimes.SplitLucas FirstPrimes.TargetEquivalence

variable {P Q : ℤ} {n x y : ℕ} {f : ℕ → ℕ}

def Covered (f : ℕ → ℕ) (n x : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, 0 < i ∧ i ∣ n ∧ i < n) ∧
    IsSquare (x * ∏ i ∈ s, f i)

theorem Covered.mul (nz : ∀ j, 0 < j → f j ≠ 0) (hx : Covered f n x)
    (hy : Covered f n y) : Covered f n (x*y) := by
  obtain ⟨s,hs,sq⟩ := hx
  obtain ⟨t,ht,tq⟩ := hy
  have all : ∀ i ∈ s ∪ t, 0 < i ∧ i ∣ n ∧ i < n := by
    intro i h
    exact (mem_union.mp h).elim (hs i) (ht i)
  refine ⟨(s ∪ t) \ (s ∩ t), fun i h => all i (mem_sdiff.mp h).1, ?_⟩
  let d := ∏ i ∈ s ∩ t, f i
  have dn : d ≠ 0 := prod_ne_zero_iff.mpr fun i h => nz _ (hs i (mem_inter.mp h).1).1
  have sub : s ∩ t ⊆ s ∪ t := fun i h => mem_union.mpr (.inl (mem_inter.mp h).1)
  let a := x*y*∏ i ∈ (s ∪ t) \ (s ∩ t), f i
  have h : IsSquare (a*d^2) := by
    unfold a d
    rw [pow_two, ← mul_assoc, mul_assoc (x*y), prod_sdiff sub, mul_assoc, prod_union_inter,
      mul_mul_mul_comm]
    exact sq.mul tq
  obtain ⟨b,hb⟩ := h
  rw [← pow_two] at hb
  obtain ⟨r,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show d^2 ∣ b^2 by rw [← hb]; exact dvd_mul_left _ _)
  rw [mul_pow, mul_comm (d^2)] at hb
  exact ⟨r, by rw [← pow_two]; exact mul_right_cancel₀ (pow_ne_zero 2 dn) hb⟩

theorem covered_prod (nz : ∀ j, 0 < j → f j ≠ 0) (s : Finset ℕ) (g : ℕ → ℕ)
    (each : ∀ i ∈ s, Covered f n (g i)) : Covered f n (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,1,by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (each i (mem_insert_self _ _)).mul nz
      (ih (fun j hj => each j (mem_insert_of_mem hj)))

theorem covered_final (nz : ∀ j, 0 < j → f j ≠ 0) (g : ℕ → ℕ)
    (fac : ∀ j, 1 < j → f j = g j * ∏ i ∈ (j.divisors.erase 1).erase j, g i)
    (hn : 1 < n) (sqn : IsSquare (g n)) : Covered f n (f n) := by
  have early (j : ℕ) (one : 1 < j) (dv : j ∣ n) (lt : j < n) : Covered f n (g j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have z : Covered f n (∏ i ∈ (j.divisors.erase 1).erase j, g i) := by
        apply covered_prod nz
        intro i hi
        obtain ⟨ne,hi⟩ := mem_erase.mp hi
        obtain ⟨u,hi⟩ := mem_erase.mp hi
        have d := (Nat.mem_divisors.mp hi).1
        have := Nat.pos_of_dvd_of_pos d (by omega : 0 < j)
        have := Nat.le_of_dvd (by omega : 0 < j) d
        exact ih i (by omega) (by omega) (d.trans dv) (by omega)
      have a : Covered f n (f j) := by
        refine ⟨{j},?_,f j,by simp⟩
        simpa using And.intro (by omega : 0 < j) (And.intro dv lt)
      obtain ⟨s,hs,hq⟩ := z.mul nz a
      refine ⟨s,hs,?_⟩
      rw [fac j one] at hq
      let r := ∏ i ∈ (j.divisors.erase 1).erase j, g i
      have rn : r ≠ 0 := (mul_ne_zero_iff.mp ((fac j one) ▸ nz j (by omega) :
        g j * r ≠ 0)).2
      obtain ⟨b,hb⟩ := hq
      have e : (g j * ∏ i ∈ s, f i)*r^2 = b^2 := by rw [sq b,← hb]; unfold r; ring
      obtain ⟨w,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
        (show r^2 ∣ b^2 by rw [← e]; exact dvd_mul_left _ _)
      rw [mul_pow, mul_comm (r^2)] at e
      exact ⟨w, by rw [← pow_two]; exact mul_right_cancel₀ (pow_ne_zero 2 rn) e⟩
  rw [fac n hn]
  apply Covered.mul nz
  · exact ⟨∅,by simp,by simpa using sqn⟩
  apply covered_prod nz
  intro i hi
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  obtain ⟨u,hi⟩ := mem_erase.mp hi
  have d := (Nat.mem_divisors.mp hi).1
  have := Nat.pos_of_dvd_of_pos d (by omega : 0 < n)
  have := Nat.le_of_dvd (by omega : 0 < n) d
  exact early _ (by omega) d (by omega)

theorem no_relation (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hn : 0 < n) (w : Witness P Q n) (s : Finset ℕ)
    (bounds : ∀ i ∈ s, 0 < i ∧ i < n) :
    ¬ IsSquare ((W P Q n).natAbs * ∏ i ∈ s, (W P Q i).natAbs) := by
  obtain ⟨p,pr,_,rank,odd⟩ := w
  have nz (i : ℕ) (hi : 0 < i) : (W P Q i).natAbs ≠ 0 := by
    rw [minus]
    exact Int.natAbs_ne_zero.mpr (nonzero hp hd i hi)
  have nzp : ∏ i ∈ s, (W P Q i).natAbs ≠ 0 :=
    prod_ne_zero_iff.mpr fun i h => nz i (bounds i h).1
  have zero : (∏ i ∈ s, (W P Q i).natAbs).factorization p = 0 := by
    rw [Nat.factorization_prod_apply (fun i h => nz i (bounds i h).1)]
    apply sum_eq_zero
    intro i hi
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [rank]
    exact Nat.not_dvd_of_pos_of_lt (bounds i hi).1 (bounds i hi).2
  rintro ⟨y,h⟩
  rw [← pow_two] at h
  have e := congrArg (fun m : ℕ => m.factorization p) h
  dsimp only at e
  rw [Nat.factorization_mul (nz n hn) nzp,Finsupp.add_apply,zero,add_zero,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at e
  rw [Nat.odd_iff,e] at odd
  omega

/-- A square relation can always be supported on divisors of n. -/
theorem failure_iff_relation (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) :
    ¬ Witness P Q n ↔ ∃ s : Finset ℕ, (∀ i ∈ s, 0 < i ∧ i ∣ n ∧ i < n) ∧
      IsSquare ((W P Q n).natAbs * ∏ i ∈ s, (W P Q i).natAbs) := by
  constructor
  · intro h
    have fac : Factors P (-Q) (signedPart P (-Q)) :=
      signed_factors (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right (nonzero hp hd)
    have absprod (s : Finset ℕ) : (∏ i ∈ s, signedPart P (-Q) i).natAbs =
        ∏ i ∈ s, (signedPart P (-Q) i).natAbs := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih => rw [prod_insert hj,prod_insert hj,Int.natAbs_mul,ih]
    apply covered_final (f:=fun i => (W P Q i).natAbs)
      (g:=fun i => (signedPart P (-Q) i).natAbs) _ _ (by omega)
    · obtain ⟨y,hy⟩ := failure_square_complete co hp hd hq hn h
      exact ⟨y,by rw [hy,sq]⟩
    · intro j hj
      dsimp only
      rw [minus]
      exact Int.natAbs_ne_zero.mpr (nonzero hp hd j hj)
    · intro j hj
      dsimp only
      rw [minus,factor_split fac hj,Int.natAbs_mul,absprod]
  · rintro ⟨s,b,h⟩ w
    exact no_relation hp hd (by omega) w s (fun i hi => ⟨(b i hi).1,(b i hi).2.2⟩) h

end FirstPrimes.SplitReturn
#print axioms FirstPrimes.SplitReturn.failure_iff_relation
#print axioms FirstPrimes.SplitReturn.no_relation
