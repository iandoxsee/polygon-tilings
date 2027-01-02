import SignGraph

namespace Granville.TwoStep

section Algebra
variable {R W : Type*} [CommRing R] [AddCommGroup W]
  (tr : R →+ W) (sq : ∀ x, tr (x^2) = tr x)

include sq in
/-- The second bit joins the middle vertex to an orbit constant. -/
theorem midpoint (x y : R) :
    tr ((y+x^2)*(x+y^4)) =
    tr ((x+x^2)*y^2) + (tr (x^3) + tr (y^5)) := by
  have eq : (y+x^2)*(x+y^4) = x*y+(x*y^2)^2+(x^3+y^5) := by ring
  rw [eq, map_add, map_add, sq, map_add,
      show (x+x^2)*y^2 = x*y^2+(x*y)^2 by ring,map_add,sq,add_comm (tr (x*y))]

include sq in
theorem invariant (y : R) : tr ((y^2)^5) = tr (y^5) := by
  rw [show (y^2)^5=(y^5)^2 by ring,sq]

include sq in
/-- For arbitrary edges the two second bits recover a cross link. -/
theorem shifted (x y z : R) (binary : ∀ u : W, u+u=0) :
    tr ((y+x^2)*(x+z)) + tr ((y^2+x^2)*(x+z^2)) =
    tr ((x+x^2)*y^2) + tr ((x+x^2)*z) := by
  rw [show (y+x^2)*(x+z) = x*y + x^3 + y*z + x^2*z by ring,
      show (y^2+x^2)*(x+z^2) = x*y^2 + x^3 + (y*z)^2 + (x*z)^2 by ring,
      show (x+x^2)*y^2 = x*y^2 + (x*y)^2 by ring,
      add_mul x (x^2) z]
  -- The Frobenius pair here is y*z and y^2*z^2.
  simp only [map_add,sq]
  linear_combination (norm := abel) binary (tr (x^3)) + binary (tr (y*z))
end Algebra

section Blocks
variable {V : Type*}
def hit (v : ℕ → V) (h : V) (i : ℕ) : Prop :=
  v i = v (i+2) ∧ v (i+1) = h

theorem four (v : ℕ → V) (h : V) (i : ℕ)
    (a : hit v h i) (b : hit v h (i+1)) :
    ∀ j, i ≤ j → j < i+4 → v j = h := by
  intro j lo hi
  obtain ⟨a0,a1⟩ := a
  obtain ⟨b0,b1⟩ := b
  have cases : j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact a0.trans b1
  · exact a1
  · exact b1
  · exact b0.symm.trans a1

theorem six (v : ℕ → V) (h : V) (i : ℕ)
    (a : hit v h i) (b : hit v h (i+2)) (c : hit v h (i+3)) :
    ∀ j, i ≤ j → j < i+6 → v j = h := by
  intro j lo hi
  have tail := four v h (i+2) b c
  rcases (show j=i ∨ j=i+1 ∨ i+2 ≤ j by omega) with eq|eq|ge
  · rw [eq]; exact a.1.trans (tail _ le_rfl (by omega))
  · rw [eq]; exact a.2
  · exact tail _ ge (by omega)

/-- Choose starts before knowing the values or which tests succeed.
    At length 2m the list needs just m quartets. -/
theorem schedule (m : ℕ) (hm : 2 ≤ m) (i : ℕ) :
    ∃ starts : List ℕ, starts.length = m ∧
      (∀ j ∈ starts, i ≤ j ∧ j+2 < i+2*m) ∧
      ∀ (v : ℕ → V) (h : V), (∀ j ∈ starts, hit v h j) →
        ∀ j, i ≤ j → j < i+2*m → v j = h := by
  induction m using Nat.strong_induction_on generalizing i with
  | h m ih =>
    rcases (show m=2 ∨ m=3 ∨ 4 ≤ m by omega) with rfl|rfl|big
    · refine ⟨[i,i+1],rfl,?_,?_⟩
      · simp
      · intro v h p
        exact four v h i (p _ (by simp)) (p _ (by simp))
    · refine ⟨[i,i+2,i+3],rfl,?_,?_⟩
      · simp
      · intro v h p
        exact six v h i (p _ (by simp)) (p _ (by simp)) (p _ (by simp))
    obtain ⟨l,sz,bound,all⟩ := ih (m-2) (by omega) (by omega) (i+4)
    refine ⟨i::(i+1)::l,?_,?_,?_⟩
    · simp only [List.length_cons]; omega
    · intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with eq|eq|mem
      · omega
      · omega
      · have := bound j mem
        omega
    · intro v h p j low high
      by_cases test : j < i+4
      · exact four v h i (p _ (by simp)) (p _ (by simp)) j low test
      · exact all v h (fun t ht => p t (by simp [ht])) j (by omega) (by omega)

/-- One failure of equality among values forces both sign success
    and a nonzero terminal bit on the very same scheduled quartet. -/
theorem simultaneous (m : ℕ) (hm : 2 ≤ m) :
    ∃ starts : List ℕ, starts.length = m ∧
      (∀ j ∈ starts, j+2 < 2*m) ∧
      ∀ (v : ℕ → V) (h : V) (sign : ℕ → Prop),
      (∀ j ∈ starts, sign j) →
      ∀ a b, a < 2*m → b < 2*m → v a ≠ v b →
      ∃ j ∈ starts, sign j ∧ (v j ≠ v (j+2) ∨ v (j+1) ≠ h) := by
  classical
  obtain ⟨s,size,ok,all⟩ := schedule (V := V) m hm 0
  refine ⟨s,size,fun j hj => by have := ok j hj; omega,?_⟩
  intro v h sign yes a b ha hb ne
  by_contra! no
  have p : ∀ j ∈ s, hit v h j := fun j hj => no j hj (yes j hj)
  exact ne ((all v h p a (by omega) (by omega)).trans
    (all v h p b (by omega) (by omega)).symm)

end Blocks

#print axioms simultaneous

#print axioms midpoint
#print axioms invariant
#print axioms shifted
#print axioms schedule

/-- Three pairs of orbit colors with prescribed differences.
    Translating the two target colors cannot increase this bound. -/
theorem multiplicities {I : Type*} [Fintype I] (m : I → ℕ)
    (a b : Equiv.Perm I) :
    ∑ i, m i * m (a i) * m (b i) ≤ ∑ i, (m i)^3 := by
  have h (x y z : ℕ) : 3*(x*y*z) ≤ x^3 + y^3 + z^3 := by
    have u : 3*((x:ℤ)*y*z) ≤ x^3 + y^3 + z^3 := by
      have pos : 0 ≤ ((x:ℤ)+y+z)*((x-y)^2+(y-z)^2+(z-x)^2) := by positivity
      linarith
    exact_mod_cast u
  have tot := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h (m i) (m (a i)) (m (b i)))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp a (fun i => m i ^ 3), Equiv.sum_comp b (fun i => m i ^ 3)] at tot
  omega

#print axioms multiplicities
end Granville.TwoStep
