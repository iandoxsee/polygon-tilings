import TripleTransfer
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Input from the squarefree obstruction

Starting with a signed exceptional square and the nonzero-square
criterion on its reductions, derive the divisibility conclusion at 3.
-/
namespace FirstPrimes.PairSpan.Triple
open NumberTheorySymbols

variable {p q h H : ℕ} {P Q A z : ℤ}

/-- Choose roots without assuming that the quadratic splits over the prime field. -/
theorem reduction_exists (P : ℤ) (hp : p.Prime) (ho : Odd p)
    (hne : ¬ (p:ℤ) ∣ Q) : Nonempty (Reduction p P Q) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have h2 : (2:K) ≠ 0 := by
    intro hz
    have hd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((P:K)^2 - 4*(Q:K)) (by decide : 0 < 2)
  let a := ((P:K)+w)/2
  let b := ((P:K)-w)/2
  have hsum : a + b = (P:K) := by
    dsimp [a,b]
    rw [← add_div, div_eq_iff h2]
    ring
  have hprod : a*b = (Q:K) := by
    dsimp [a,b]
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2 h2),
      show ((P:K)+w)*((P:K)-w) = P^2-w^2 by ring, hw]
    ring
  have hn : a*b ≠ 0 := hprod.symm ▸ mt (CharP.intCast_eq_zero_iff K p Q).mp hne
  exact ⟨⟨K, a, b, a/b, left_ne_zero_of_mul hn, right_ne_zero_of_mul hn, hsum,
    hprod, (div_mul_cancel₀ a (right_ne_zero_of_mul hn)).symm⟩⟩

def exceptional (q : ℕ) : ℤ := if q%4 = 1 then -(q:ℤ) else q

theorem prime_transfer (ho : Odd q) (hp : Odd p) (hf : A = exceptional q * z^2)
    (hs : ∃ y : ℤ, y.gcd p = 1 ∧ A ≡ y^2 [ZMOD (p:ℤ)]) :
    J((p:ℤ) | q) = ZMod.χ₄ p := by
  obtain ⟨y,hy,hm⟩ := hs
  have hJ : J(A | p) = 1 := (jacobiSym.mod_left' (b := p) hm).trans (jacobiSym.sq_one' hy)
  rw [hf, jacobiSym.mul_left, jacobiSym.pow_left] at hJ
  have hu : J(exceptional q | p) = 1 := by
    rcases jacobiSym.trichotomy z p with e|e|e <;> rw [e] at hJ <;> norm_num at hJ
    all_goals exact hJ
  have oq := Nat.odd_iff.mp ho
  have op := Nat.odd_iff.mp hp
  rw [← jacobiSym.quadratic_reciprocity_if op oq]
  unfold exceptional at hu
  rcases (show q%4 = 1 ∨ q%4 = 3 by omega) with hq|hq
  · rw [if_pos hq, jacobiSym.neg _ hp] at hu
    rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with e|e
    · simp [hq,e,ZMod.χ₄_nat_one_mod_four e] at hu ⊢
      exact hu
    · simp [hq,e,ZMod.χ₄_nat_three_mod_four e] at hu ⊢
      omega
  · rw [if_neg (by omega)] at hu
    rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with e|e
    · simp [hq,e,ZMod.χ₄_nat_one_mod_four e,hu]
    · simp [hq,e,ZMod.χ₄_nat_three_mod_four e,hu]

/-- The local nonzero-square input in §§2–3 of sqfree.md. -/
def SquareCriterion (P Q A : ℤ) (q H : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ q →
  ((p:ℤ) ∣ Q*(P^2-4*Q) ∨
    ∃ s : Reduction p P Q, (orderOf s.r ∣ q-1 ∨ orderOf s.r ∣ q+1) ∧ orderOf s.r ≠ H) →
  ∃ y : ℤ, y.gcd p = 1 ∧ A ≡ y^2 [ZMOD (p:ℤ)]

theorem criterion (ho : Odd q) (hf : A = exceptional q * z^2)
    (hs : SquareCriterion P Q A q H) : LocalCriterion P Q q H := by
  intro p hp op hn htest
  apply prime_transfer ho op hf
  apply hs p hp op hn
  by_cases he : (p:ℤ) ∣ Q
  · exact Or.inl (dvd_mul_of_dvd_left he _)
  obtain ⟨s⟩ := reduction_exists P hp op he
  exact Or.inr ⟨s,htest s⟩

theorem square_forces_three (hp : Odd P) (he : Even Q) (hqpos : 0 < Q)
    (hh : 3 ≤ h) (ho : Odd h) (hq : q.Prime) (hq3 : 3 < q)
    (s : Reduction q P Q) (hs : orderOf s.r = H) (hc : Rows Q q h H)
    (hd : H ∣ neighbor q) (hf : A = exceptional q * z^2)
    (localSq : SquareCriterion P Q A q H) :
    3 ∣ h ∧ ¬ 3 ∣ neighbor q / (2*h) := by
  have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
  apply three_forced hp he hqpos hh ho hq hq3 s hs hc
    (criterion (Nat.odd_iff.mpr hqodd) hf localSq)
  apply (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd
  · unfold neighbor
    split <;> omega
  · apply dvd_trans _ hd
    rcases hc with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]

/-- At a squarefree index n = Hq the neighboring even number has
exactly one factor of 3. The squarefree obstruction itself, the order
and the character of Q remain hypotheses here. -/
theorem exact_three (hcop : P.gcd Q = 1) (he : Q%4 = 2) (hΔ : P^2-4*Q < 0)
    (hh : 3 ≤ h) (ho : Odd h) (hq : q.Prime) (hq3 : 3 < q)
    (hsq : Squarefree (H*q)) (s : Reduction q P Q) (hs : orderOf s.r = H)
    (hc : Rows Q q h H) (hd : H ∣ neighbor q) (hf : A = exceptional q * z^2)
    (localSq : SquareCriterion P Q A q H) :
    3 ∣ h ∧ 3 ∣ neighbor q ∧ ¬ 9 ∣ neighbor q := by
  have he2 : (2:ℤ) ∣ Q := by omega
  have hp : Odd P := by
    have h2 : ¬ (2:ℤ) ∣ P := by
      intro e
      have d := Int.dvd_gcd (c := 2) e he2
      rw [hcop] at d
      omega
    exact Int.odd_iff.mpr (by omega)
  have hQ : 0 < Q := by have := sq_nonneg P; omega
  have hH : h ∣ H := by rcases hc with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  have h2h : 2*h ∣ neighbor q := by
    apply (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd _ (hH.trans hd)
    have := hq.eq_two_or_odd.resolve_left (by omega)
    unfold neighbor
    split <;> omega
  obtain ⟨ht,hn⟩ := square_forces_three hp (even_iff_two_dvd.mpr he2) hQ
    hh ho hq hq3 s hs hc hd hf localSq
  refine ⟨ht,ht.trans (hH.trans hd),?_⟩
  intro h9
  let D := neighbor q / (2*h)
  have h3D : Nat.Coprime 3 (2*D) := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun e => hn ((Nat.prime_three.dvd_mul.mp e).resolve_left (by decide)))
  have h9D : Nat.Coprime 9 (2*D) := h3D.pow_left 2
  have eq : h*(2*D) = neighbor q := by
    rw [← mul_assoc, mul_comm h 2]
    exact Nat.mul_div_cancel' h2h
  have d := h9D.dvd_of_dvd_mul_right (eq.symm ▸ h9 : 9 ∣ h*(2*D))
  have hu := hsq (3 : ℕ) (d.trans (hH.trans (dvd_mul_right H q)))
  have := Nat.isUnit_iff.mp hu
  omega

#print axioms square_forces_three
#print axioms exact_three
end FirstPrimes.PairSpan.Triple
