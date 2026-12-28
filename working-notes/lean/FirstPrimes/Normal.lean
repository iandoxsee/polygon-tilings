import FirstPrimes.Border

namespace FirstPrimes.Normal
open Matrix FirstPrimes.Border
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Live (H : Matrix ι ι ℤ) := Nonempty ι → ∃ i, Odd (H i i)

theorem even_sum (H : Matrix ι ι ℤ) (hs : Hᵀ = H) (he : ∀ i, ¬Odd (H.adjugate i i))
    (x : ι → ℤ) : Even (Q H x) := by
  have aux (s : Finset ι) : Even (Q H (∑ j ∈ s, x j • Pi.single j 1)) := by
    induction s using Finset.induction_on with
    | empty => simp [Q]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have e := expand H hs (Pi.single i 1) (∑ j ∈ s, x j • Pi.single j 1) (x i) 1
      rw [one_smul,one_pow,one_mul] at e
      rw [e]
      apply Even.add _ ih
      apply Even.add
      · apply Even.mul_left
        simpa [Q] using Int.not_odd_iff_even.mp (he i)
      · exact ((even_two.mul_right _).mul_right _).mul_right _
  have h : ∑ j, x j • Pi.single j 1 = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  exact h ▸ aux Finset.univ

theorem diag (H : Matrix ι ι ℤ) (hs : Hᵀ = H) (hd : Odd H.det) (j : ι)
    (hj : Odd (H j j)) : ∃ i, Odd (H.adjugate i i) := by
  by_contra! hn
  have e := even_sum H hs hn (H *ᵥ Pi.single j 1)
  unfold Q at e
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,dotProduct_smul,
    dotProduct_single_one,mulVec_single_one,smul_eq_mul] at e
  exact Int.not_odd_iff_even.mpr e (hd.mul hj)

def Good (H : Matrix ι ι ℤ) (i : ι) (x : ι → ℤ) : Prop :=
  x i = 1 ∧ Odd (Q H x) ∧ (Nontrivial ι → ∃ j, j ≠ i ∧
    Odd (H j j - 2*x j*H i j + (x j)^2*H i i))

theorem choose [Nonempty ι] (H : Matrix ι ι ℤ) (hs : Hᵀ = H) (hd : Odd H.det)
    (hl : Live H) : ∃ i x, Good H i x := by
  have easy (i : ι) (hi : Odd (H.adjugate i i))
      (hj : Nontrivial ι → ∃ j, j ≠ i ∧ Odd (H j j)) : ∃ i x, Good H i x := by
    refine ⟨i,Pi.single i 1,by simp,by simpa [Q] using hi,fun nt => ?_⟩
    obtain ⟨j,hj,h⟩ := hj nt
    exact ⟨j,hj,by simpa [Pi.single_apply,hj] using h⟩
  obtain ⟨j,hj⟩ := hl inferInstance
  obtain ⟨i,hi⟩ := diag H hs hd j hj
  by_cases e : j=i
  · subst j
    by_cases h : Nontrivial ι
    · obtain ⟨k,hk⟩ := exists_ne i
      by_cases h1 : Odd (H k k)
      · exact easy i hi (fun _ => ⟨k,hk,h1⟩)
      by_cases h2 : Odd (H.adjugate k k)
      · exact easy k h2 (fun _ => ⟨i,hk.symm,hj⟩)
      refine ⟨i,Pi.single i 1 + Pi.single k 1,by simp [hk.symm],?_,?_⟩
      · have g := expand H hs (Pi.single i 1) (Pi.single k 1) 1 1
        simp [Q] at g
        simp [Q,g]
        simp only [Int.odd_iff] at *
        omega
      · exact fun _ => ⟨k,hk,by
          simp [hk,Int.odd_iff]
          rw [Int.odd_iff] at hj h1
          omega⟩
    exact easy i hi (fun nt => False.elim (h nt))
  exact easy i hi (fun _ => ⟨j,e,hj⟩)

theorem reQ (H : Matrix ι ι ℤ) (x : ι → ℤ) (e : κ ≃ ι) :
    Q (H.submatrix e e) (x ∘ e) = Q H x := by
  have he : (H.submatrix e e).adjugate = H.adjugate.submatrix e e :=
    adjugate_reindex e.symm H
  unfold Q
  rw [he]
  simp only [dotProduct,mulVec,submatrix_apply,Function.comp_apply]
  have hh (j : ι) := e.sum_comp (fun k => H.adjugate j k * x k)
  simp only [hh]
  exact e.sum_comp (fun j => x j * ∑ k, H.adjugate j k * x k)

end FirstPrimes.Normal
