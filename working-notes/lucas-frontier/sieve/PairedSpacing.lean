import Transform

/-! Positive inverse certificates and the two shifted rows.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N : ℕ} {ξ : K}

def ValidInverse (N : ℕ) (u : ℕ → ℕ → ℕ) : Prop :=
  ∀ a h : ℕ, h ∣ N → 1 < h → h.Coprime a → u a h < h ∧ a*u a h ≡ 1 [MOD h]

def D (K : Type*) [Field K] (N : ℕ) (u : ℕ → ℕ → ℕ) (a : ℕ) : K :=
  ∑ h ∈ N.divisors, if 1 < h ∧ h.Coprime a ∧ Squarefree (N/h)
    then W K h (u a h) else 0

theorem positiveInverse (K : Type*) [Field K] {u : ℕ → ℕ → ℕ}
    (hu : ValidInverse N u) (a : ℕ) :
    target K N a = D K N u a := by
  unfold target D
  refine sum_congr rfl ?_
  intro h hh
  have hp := Nat.pos_of_mem_divisors hh
  by_cases hf : 1 < h
  · by_cases hc : h.Coprime a
    · obtain ⟨ht,he⟩ := hu a h (Nat.mem_divisors.mp hh).1 hf hc
      have hn : u a h ≠ 0 := by
        intro eq
        simp [Nat.ModEq, eq, Nat.mod_eq_of_lt hf] at he
      have hs : h ∣ 1+a*(h-u a h) := by
        apply Nat.modEq_zero_iff_dvd.mp
        have hx := he.symm.add_right (a*(h-u a h))
        rw [← mul_add, Nat.add_sub_of_le ht.le] at hx
        exact hx.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
      have hw : W K h (h-u a h) = W K h (u a h) := by
        unfold W
        congr 1
        omega
      rw [inverseTerm K (show h-u a h < h by omega) hs, hw]
      by_cases hs2 : Squarefree (N/h)
      · rw [if_pos hs2, if_pos ⟨hf,hc,hs2⟩]
      · rw [if_neg hs2, if_neg (fun h1 => hs2 h1.2.2)]
    · simp [hc,nonunitTerm K hc]
  · have he : h=1 := by omega
    subst h
    simp [oneTerm,W]

def row (K : Type*) [Field K] (N : ℕ) (I : Finset ℕ) (a : ℕ) : K :=
  ∑ j ∈ I, W K N (a*j%N)

theorem pairedSpacing (ho : Odd N) (root : IsPrimitiveRoot ξ N)
    {u : ℕ → ℕ → ℕ} (hu : ValidInverse N u)
    (I : Finset ℕ) {a M : ℕ} (ha : 0<a) (hb : a+M<N)
    (pairing : row K N I a + row K N I (a+M) =
      unfolded ξ N a + unfolded ξ N (a+M)) :
    row K N I a + row K N I (a+M) = D K N u a + D K N u (a+M) := by
  have hx : ¬ N ∣ a := Nat.not_dvd_of_pos_of_lt ha (by omega)
  have hy : ¬ N ∣ a+M := Nat.not_dvd_of_pos_of_lt (by omega) hb
  rw [pairing, traceCorrection ho root hx, traceCorrection ho root hy,
    positiveInverse K hu, positiveInverse K hu]

end FirstPrimes.Spacing
