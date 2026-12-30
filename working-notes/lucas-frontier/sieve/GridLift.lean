import GridRows

/-! The grid reduction at one or more repeated primes.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N p r M Q k : ℕ}
    {u : ℕ → ℕ → ℕ}

/-- Both targets give precisely the three residues after one projection. -/
theorem projectNear (ho : Odd N) (hN : N = M*Q) (cop : M.Coprime Q)
    (hp : p.Prime) (sq : p^2 ∣ N)
    (lower : ExtremeOnly K (N/p) (lowerPeriod N p Q))
    (rows : Meets N M (F K N k) 0 ∨ Meets N M (F K N k) (D K N u)) :
    NearZero (2*(k:ℤ)+1) (N/p) := by
  have hd : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq
  have hper := compatiblePeriod hN cop hd
  have he := projectEither ho hp sq hper rows
  have hdodd := Nat.coprime_two_left.mp
    ((Nat.coprime_two_left.mpr ho).of_dvd_right (Nat.div_dvd_of_dvd hd))
  apply foldedNear hdodd
  have hlt := Nat.mod_lt k hdodd.pos
  exact lower _ (by unfold foldCut; omega) he

/-- Two lower extreme-only theorems suffice for the entire interior. -/
theorem twoPrimes (ho : Odd N) (hN : N = M*Q) (cop : M.Coprime Q)
    (hp : p.Prime) (hr : r.Prime) (ne : p ≠ r) (sp : p^2 ∣ N) (sr : r^2 ∣ N)
    (lp : ExtremeOnly K (N/p) (lowerPeriod N p Q))
    (lr : ExtremeOnly K (N/r) (lowerPeriod N r Q))
    (hk : 2*k < N)
    (rows : Meets N M (F K N k) 0 ∨ Meets N M (F K N k) (D K N u)) :
    k=0 ∨ k=N/2 := by
  apply nearExtreme ho hk
  exact threeResidueGlue ho.pos hp hr ne sp sr
    (projectNear ho hN cop hp sp lp rows) (projectNear ho hN cop hr sr lr rows)

theorem liftExtreme (ho : Odd N) (hN : N = M*Q) (cop : M.Coprime Q)
    (hp : p.Prime) (hr : r.Prime) (ne : p ≠ r) (sp : p^2 ∣ N) (sr : r^2 ∣ N)
    (lp : ExtremeOnly K (N/p) (lowerPeriod N p Q))
    (lr : ExtremeOnly K (N/r) (lowerPeriod N r Q)) :
    ExtremeOnly K N M := by
  intro k hk rows
  exact twoPrimes (u := fun _ _ => 0) ho hN cop hp hr ne sp sr lp lr hk (.inl rows)

def candidate (N p t : ℕ) := t*(N/p)/2

/-- A final term at a multiple of the smaller modulus may be toggled. -/
theorem sameF (K : Type*) [Field K] (hp : p.Prime) (sq : p^2 ∣ N)
    (h : N/p ∣ k+1) : F K N (k+1) = F K N k := by
  have hd : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq
  have ht : p ∣ N/p := (Nat.dvd_div_iff_mul_dvd hd).mpr (by simpa [pow_two] using sq)
  have hn : ¬N.Coprime (k+1) := fun hc =>
    hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd) (ht.trans h)
  funext a
  unfold F gridSum
  rw [sum_range_succ,show entry K N a (k+1)=0 from if_neg hn, add_zero]

/-- Exactly the floor grid suffices, even when a cutoff lies at the left
of a nonunit endpoint. -/
theorem gridFromNear (K : Type*) [Field K] (ho : Odd N)
    (hp : p.Prime) (sq : p^2 ∣ N) (hk : 2*k < N) (lo : k ≠ 0) (hi : k ≠ N/2)
    (near : NearZero (2*(k:ℤ)+1) (N/p)) :
    ∃ t, 0<t ∧ t<p ∧ F K N k = F K N (candidate N p t) := by
  have hd : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq
  let d := N/p
  have od := Nat.odd_iff.mp ho
  have he : p*d=N := Nat.mul_div_cancel' hd
  obtain ⟨i,hm,hp',hv⟩ := near
  have hv' : d ∣ (2*(k:ℤ)+1-i).natAbs := Int.natCast_dvd.mp hv
  obtain ⟨t,ht⟩ := hv'
  rw [mul_comm d t] at ht
  have h1 : 2*k ≤ t*d ∧ t*d ≤ 2*k+2 := by omega
  have ht0 : 0<t := by
    by_contra! hh
    have hh0 : t=0 := by omega
    rw [hh0,zero_mul] at h1
    omega
  have htp : t<p := by
    by_contra! hh
    have := Nat.mul_le_mul_right d hh
    omega
  refine ⟨t,ht0,htp,?_⟩
  change F K N k = F K N (t*d/2)
  by_cases q : t*d = 2*k+2
  · have hd2 : d.Coprime 2 :=
      ((Nat.coprime_two_left.mpr ho).of_dvd_right (Nat.div_dvd_of_dvd hd)).symm
    have h2 : d ∣ k+1 := hd2.dvd_of_dvd_mul_left
      (show d ∣ 2*(k+1) from ⟨t, by rw [mul_comm d]; omega⟩)
    rw [show t*d/2=k+1 by omega]
    exact (sameF K hp sq h2).symm
  rw [show t*d/2=k by omega]

theorem gridReduction (ho : Odd N) (hN : N = M*Q) (cop : M.Coprime Q)
    (hp : p.Prime) (sq : p^2 ∣ N)
    (lower : ExtremeOnly K (N/p) (lowerPeriod N p Q))
    (hk : 2*k < N) (lo : k ≠ 0) (hi : k ≠ N/2)
    (rows : Meets N M (F K N k) 0 ∨ Meets N M (F K N k) (D K N u)) :
    ∃ t, 0<t ∧ t<p ∧ F K N k = F K N (candidate N p t) :=
  gridFromNear K ho hp sq hk lo hi (projectNear ho hN cop hp sq lower rows)

end FirstPrimes.Spacing
