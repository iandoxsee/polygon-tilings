import SplitFixed

/-! Distinct descendants of coprime blocks stay coprime if siblings
have a common sum and are unitary divisors. This lemma handles repeated
splits without assumptions about prime ideals.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitProduct
open FirstPrimes.CyclotomicValuation FirstPrimes.SplitLucas FirstPrimes.SplitReturn

variable {R F : Type} [CommRing R] [CommRing F] [IsDomain R]
    {x y b b' C z t s : R} {a a' : F} {P Q : ℤ} {n : ℕ}

theorem children (par : b = b' ∨ IsCoprime b b')
    (left : b = (s+x)*(s-x)) (right : b' = (s+y)*(s-y))
    (nz : C ≠ 0) (dvd : b ∣ C)
    (unitary : ∃ d : R, C = (s+x)*d ∧ IsCoprime (s+x) d) :
    s+x = s+y ∨ IsCoprime (s+x) (s+y) := by
  rcases par with he|hc
  · have e : (x-y)*(x+y) = 0 := by
      rw [left,right] at he
      linear_combination -he
    rcases mul_eq_zero.mp e with h|h
    · exact Or.inl (by rw [sub_eq_zero.mp h])
    right
    obtain ⟨d,ed,co⟩ := unitary
    obtain ⟨r,er⟩ := dvd
    have ne : s+x ≠ 0 := (mul_ne_zero_iff.mp (ed ▸ nz : (s+x)*d ≠ 0)).1
    have dr : d = (s-x)*r := by
      apply mul_left_cancel₀ ne
      rw [← ed,er,left,mul_assoc]
    rw [dr] at co
    rw [show s+y = s-x by linear_combination h]
    exact co.of_mul_right_left
  · rw [left,right] at hc
    exact Or.inr hc.of_mul_left_left.of_mul_right_left

theorem blocks [CharZero R] (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    (signedPart P (-Q) n : R) ≠ 0 ∧ block P Q n x ∣ (signedPart P (-Q) n : R) ∧
    (block P Q n x = block P Q n y ∨ IsCoprime (block P Q n x) (block P Q n y)) := by
  have cp := Int.isCoprime_iff_gcd_eq_one.mpr co
  obtain ⟨t,_,et⟩ := chosen_pair cp hp hd (by omega) hx
  have out := outside co hp hd (dvd_trans (by decide) hq) (by omega) fail
  refine ⟨Int.cast_ne_zero.mpr (fun z => out.1 (by rw [z]; exact dvd_zero _)),⟨_,et⟩,?_⟩
  have h : 0 < n := by omega
  by_cases eq : y = x
  · exact Or.inl (by rw [eq])
  by_cases eq' : y = rev n x
  · left
    rw [eq',block,block,rev_rev h hx]
    ring
  have c := failure_coprime_cast (R := R) co hp hd hq hn fail
  rw [et] at c
  have cq : IsCoprime (P:R) (Q:R) := cp.map (Int.castRingHom R)
  have q : IsCoprime (block P Q n x) (Q:R) := by
    rw [block,sub_eq_add_neg,← mul_neg]
    exact cq.pow_left.add_mul_left_left _
  exact Or.inr (cop_block h hx hy eq eq' c.of_mul_left_left.of_mul_right_right q dvd_rfl)

omit [IsDomain R] in
/-- The equal branch is itself already a square. For the disjoint
branch the product is a unitary divisor of the same square. -/
theorem product_fixed [IsDomain F] [CharZero R]
    (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (sep : i a = i a' ∨ IsCoprime (i a) (i a'))
    {c : ℕ}
    (ha : ∃ (d : F) (y : ℕ), 0 < y ∧ c = y^2 ∧ a*d=(y:F)^2 ∧ IsCoprime a d)
    (ha' : ∃ (d : F) (y : ℕ), 0 < y ∧ c = y^2 ∧ a'*d=(y:F)^2 ∧ IsCoprime a' d) :
    ∃ d y : F, a*a'*d=y^2 ∧ IsCoprime (a*a') d := by
  rcases sep with eq|co
  · exact ⟨1,a,by rw [← inj eq,mul_one,sq],isCoprime_one_right⟩
  have cp := coprime_fixed i inj bar inv fixed co
  obtain ⟨d,y,py,ey,ed,cd⟩ := ha
  obtain ⟨d',y',_,ey',ed',cd'⟩ := ha'
  rw [← (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ey.symm.trans ey')] at ed'
  have nz : (y:F)^2 ≠ 0 := by
    apply pow_ne_zero
    intro h
    have z := congrArg i h
    rw [map_natCast,map_zero] at z
    exact (Nat.cast_ne_zero.mpr py.ne') z
  have an : a ≠ 0 := (mul_ne_zero_iff.mp (ed.symm ▸ nz : a*d ≠ 0)).1
  have an' : a' ≠ 0 := (mul_ne_zero_iff.mp (ed'.symm ▸ nz : a'*d' ≠ 0)).1
  obtain ⟨r,er⟩ := cp.mul_dvd (show a ∣ (y:F)^2 from ⟨d,ed.symm⟩) ⟨d',ed'.symm⟩
  have dr : d = a'*r := mul_left_cancel₀ an (by rw [ed,er,mul_assoc])
  have dr' : d' = a*r := mul_left_cancel₀ an' (by rw [ed',er,mul_comm a,mul_assoc])
  rw [dr] at cd
  rw [dr'] at cd'
  exact ⟨r,y,er.symm,cd.of_mul_right_right.mul_left cd'.of_mul_right_right⟩
end FirstPrimes.SplitProduct
