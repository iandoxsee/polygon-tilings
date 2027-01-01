import MovingFace
namespace Granville
open Finset

/-- Pairwise square products in a ring of integers survive reduction.
    Zero residues impose no sign constraint. -/
theorem collapseSigns {A F ι : Type} [CommRing A] [Field F] (red : A →+* F)
    (v : ι → A) (sq : ∀ i j, ∃ w, v i * v j = w^2)
    (chi : F → ℤ) (mul : ∀ x y, chi (x*y) = chi x * chi y)
    (sgn : ∀ x, x ≠ 0 → chi x = 1 ∨ chi x = -1) :
    ∀ i j, red (v i) ≠ 0 → red (v j) ≠ 0 → chi (red (v i)) = chi (red (v j)) := by
  intro i j hi hj
  obtain ⟨w,hw⟩ := sq i j
  have e : red (v i) * red (v j) = red w * red w := by
    rw [←map_mul,hw,map_pow,pow_two]
  have nz : red w ≠ 0 := fun z => mul_ne_zero hi hj (by rw [e,z,zero_mul])
  have f := congrArg chi e
  rw [mul,mul] at f
  rcases sgn _ hi with a|a <;> rcases sgn _ hj with b|b <;>
    rcases sgn _ nz with c|c <;> rw [a,b,c] at f <;> norm_num at f <;> omega

/-- The same displacement must absorb every accepted prime. -/
theorem collapseProduct (L : Finset ℕ) (D : ℕ)
    (pr : ∀ l ∈ L, Nat.Prime l) (dv : ∀ l ∈ L, l ∣ D) :
    (∏ l ∈ L, l) ∣ D := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert l L ne ih =>
    rw [prod_insert ne]
    have p := pr l (by simp)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (dv l (by simp))
      (ih (fun i h => pr i (by simp [h])) (fun i h => dv i (by simp [h])))
    apply p.coprime_iff_not_dvd.mpr
    intro h
    obtain ⟨i,hi,d⟩ := (p.prime.dvd_finsetProd_iff (S:=L) (g:=fun i => i)).mp h
    have e := (Nat.prime_dvd_prime_iff_eq p (pr i (by simp [hi]))).mp d
    exact ne (e.symm ▸ hi)

/-- Uniform in P. B bounds |Q|. -/
theorem collapseHeight {P B M D : ℕ} {L : Finset ℕ}
    (pr : ∀ l ∈ L, Nat.Prime l) (dv : ∀ l ∈ L, l ∣ D)
    (nz : 0 < D) (size : D ≤ B*P*(P*P+4*B))
    (mass : B*M*(M*M+4*B) < ∏ l ∈ L, l) :
    M < P := by
  by_contra! h
  have d := Nat.le_of_dvd nz (collapseProduct L D pr dv)
  have u : B*P*(P*P+4*B) ≤ B*M*(M*M+4*B) := by gcongr
  exact (not_lt_of_ge (d.trans (size.trans u))) mass

#print axioms collapseSigns
#print axioms collapseProduct
#print axioms collapseHeight
end Granville
