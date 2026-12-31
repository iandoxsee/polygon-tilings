import HighDigit

/-! A concrete family with unbounded dyadic valuation, and a counterexample
to ignoring the discriminant in the negative-Q cutoffs.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.HighDigit
open SplitLucas TargetEquivalence Lucas

theorem trace_power (q : ℤ) (d : ℕ) : traceAt (q+1) q d = q^d+1 := by
  unfold traceAt
  induction d using Nat.twoStepInduction with
  | zero => simp [V]
  | one => simp [V]
  | more j h k =>
    rw [V.eq_3,h,k,pow_succ q (j+1),pow_succ q j]
    ring

theorem all_powers {d n : ℕ} (hd : 7 ≤ d) (hn : 1 < n) :
    Witness ((4:ℤ)^d+1) ((4:ℤ)^d) n := by
  rw [←trace_power]
  exact every (u:=1) (by decide) (by decide) (by decide)
    (.inl ⟨.inl (by decide),hd⟩) n hn

/-- U18 U3 U6 U9 = (19 · 65 · 1165)², so no first prime has odd valuation.
Indeed Q=-4 here, but the odd squarefree part of -Q·Δ is 17. -/
theorem negative_exception : ¬ Witness 1 (-4) 18 := by
  intro w
  apply SplitReturn.no_relation (by decide) (by decide) (by decide) w {3,6,9}
  · simp
  · refine ⟨19*65*1165,?_⟩
    simp only [Finset.prod_insert (by decide : (3:ℕ) ∉ ({6,9} : Finset ℕ)),
      Finset.prod_insert (by decide : (6:ℕ) ∉ ({9} : Finset ℕ)),Finset.prod_singleton]
    decide +kernel

#print axioms all_powers
#print axioms negative_exception
end FirstPrimes.HighDigit

namespace FirstPrimes.HighDigit
/-- All real embeddings see the same nonnegative square root.
Applying the constant-coordinate functional makes it integral. -/
theorem positive_root {F : Type} [CommRing F] [Nontrivial F] {p : PowerBasis ℤ F}
    (E : LatticeReal.Places p) {u : F} {Q : ℤ} (hu : u^2 = (Q:F))
    (pos : ∀ i, 0 ≤ E.σ i u) :
    IsSquare Q := by
  let j : Fin p.dim := ⟨0,p.dim_pos⟩
  let L := p.basis.coord j
  have one : L 1 = 1 := by
    have h : p.basis j = 1 := by rw [p.basis_eq_pow]; simp [j]
    rw [← h]
    simp only [L,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same]
  obtain ⟨w,rep⟩ := LatticeReal.weights E L
  have sw : (∑ i, w i) = 1 := by simpa [one] using (rep 1).symm
  have eq (i : Fin p.dim) : (E.σ i u)^2 = (Q:ℝ) := by
    rw [←map_pow,hu,map_intCast]
  have same (i : Fin p.dim) : E.σ i u = E.σ j u :=
    (pow_left_inj₀ (pos i) (pos j) (by decide : 2 ≠ 0)).mp ((eq i).trans (eq j).symm)
  have e : (L u : ℝ) = E.σ j u := by simp only [rep,same,←Finset.sum_mul,sw,one_mul]
  refine ⟨L u,?_⟩
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_mul,e,←sq,eq]

theorem fourth_root {F : Type} [CommRing F] [Nontrivial F] {p : PowerBasis ℤ F}
    (E : LatticeReal.Places p) {u : F} {Q : ℤ} (hu : u^4 = (Q:F)) :
    IsSquare Q :=
  positive_root E (by rw [←pow_mul]; exact hu : (u^2)^2 = (Q:F))
    (fun i => by rw [map_pow]; exact sq_nonneg _)

/-- Even rescaling the second split by a common factor does not evade
the obstruction. The required real square ratio would change sign
under a conjugation sending v to -v. -/
theorem rescaled {F : Type} [CommRing F] [Nontrivial F] {p : PowerBasis ℤ F}
    (E : LatticeReal.Places p) {v u w : F} {P Q : ℤ}
    (hp : 0 < P) (hd : 4*Q < P^2) (hv : v^2 = (Q:F))
    (hw : ∀ i, E.σ i w ≠ 0) (fit : ((P:F)+2*v)*u^2 = v*w^2) :
    IsSquare Q := by
  apply positive_root E hv
  intro i
  have a := congrArg (E.σ i) fit
  rw [map_mul,map_add,map_mul,map_ofNat,map_intCast,map_pow,map_mul,map_pow] at a
  have b : (E.σ i v)^2 = (Q:ℝ) := by rw [←map_pow,hv,map_intCast]
  have c : 0 < (P:ℝ) := by exact_mod_cast hp
  have d : 4*(Q:ℝ) < (P:ℝ)^2 := by exact_mod_cast hd
  have pos : 0 < (P:ℝ)+2*E.σ i v := by
    by_contra! e
    have f := mul_nonneg_of_nonpos_of_nonpos e (show 2*E.σ i v-(P:ℝ) ≤ 0 by linarith)
    nlinarith
  by_contra! bad
  have h := mul_neg_of_neg_of_pos bad (sq_pos_of_ne_zero (hw i))
  rw [←a] at h
  exact (mul_nonneg pos.le (sq_nonneg _)).not_gt h

#print axioms fourth_root
#print axioms rescaled
end FirstPrimes.HighDigit
