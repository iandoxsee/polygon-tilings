import NormCore
import NormMaps
import NormTrace

/-! Read the norm congruence in the integral cyclotomic order and
compute the same norm by real diagonalization.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CycloFixed
open Finset
variable {m : ℕ}

theorem exclude_norm (hm : 3<m) (om : Odd m) (sf : Squarefree m) (deg : 4 ∣ m.totient)
    {w x d : F m} {W : ℤ} {y : ℕ}
    (mod8 : (8:ℤ) ∣ W-1) (sqw : w^2=(W:F m))
    (odd : (2:F m) ∣ w-1) (diff : (2:O m) ∣ i hm x - i hm (theta m))
    (py : 0 < y) (sq : (w+4*x)*d=(y:F m)^2) (co : IsCoprime (w+4*x) d) :
    False := by
  let a := w+4*x
  have nz (j) : (real hm).σ j a ≠ 0 := by
    have h := congrArg ((real hm).σ j) sq
    rw [map_mul,map_pow,map_natCast] at h
    exact left_ne_zero_of_mul (h.symm ▸ pow_ne_zero 2 (Nat.cast_ne_zero.mpr py.ne') :
      (real hm).σ j a * (real hm).σ j d ≠ 0)
  have na : a ≠ 0 := by
    intro h
    exact nz ⟨0,(pf hm).dim_pos⟩ (by rw [h,map_zero])
  obtain ⟨u,hu⟩ := odd
  have ha : a=1+2*(u+2*x) := by unfold a; linear_combination hu
  obtain ⟨z,hz⟩ := LatticeReal.norm_square (real hm) na sq co ha nz
  let r := fun (j : Fin (pf hm).dim) => (rho hm j).comp (i hm)
  have val (j) (v : F m) : (O m).val (r j v) = ((real hm).σ j v : ℂ) :=
    (rho_val hm j _).trans (extend hm j v)
  have e : Even (Fintype.card (Fin (pf hm).dim)) := by
    rw [Fintype.card_fin,Nat.even_iff]
    rw [totient_card hm,pf_card hm] at deg
    omega
  have w2 (j) : (r j w)^2 = (W:O m) := by rw [←map_pow,sqw,map_intCast]
  obtain ⟨s,hs,ctr⟩ := NormCore.center (fun j => r j w) w2 mod8 e
  have ow (j) : (2:O m) ∣ r j w-1 := by
    simpa only [map_sub,map_one,map_ofNat] using map_dvd (r j) (show (2:F m) ∣ w-1 from ⟨_,hu⟩)
  have par (j) : (2:O m) ∣ r j x - r j (theta m) := by
    simpa only [map_sub,map_ofNat, RingHom.comp_apply] using map_dvd (rho hm j) diff
  have trace : (∑ j, r j (theta m)) = 1 ∨ (∑ j, r j (theta m)) = -1 := by
    have f : Function.Injective (O m).val := Subtype.coe_injective
    apply Or.imp (fun h => f h) (fun h => f h)
    simp only [map_sum,val,←Complex.ofReal_sum,map_one,map_neg]
    rcases trace_one hm om sf with h|h <;> simp [h]
  have tr := NormCore.odd_trace (fun j => r j x) _ par trace
  apply NormDigit.obstruction (nonunit_two hm) (fun j => r j w) (fun j => r j x)
    ow univ tr hs ctr
  refine ⟨z,?_⟩
  have f : Function.Injective (O m).val := Subtype.coe_injective
  have prod : (O m).val (∏ j, (r j w+4*r j x)) = (↑(∏ j, (real hm).σ j a):ℂ) := by
    rw [map_prod, Complex.ofReal_prod]
    apply prod_congr rfl
    intro j _
    rw [←val]
    simp only [a,map_add,map_mul,map_ofNat]
  rcases hz with h|h
  · left; apply f; rw [prod,h]; simp
  · right; apply f; rw [prod,h]; simp

#print axioms exclude_norm
end FirstPrimes.CycloFixed
