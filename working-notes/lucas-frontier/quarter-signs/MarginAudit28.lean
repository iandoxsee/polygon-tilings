import RationalTriple
import Admissible27

namespace Granville.MarginAudit
open LayerPrimitive ExceptionAudit OAI.NumberTheory.ABC
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private theorem rad_upper {x R : ℕ} (h : x ∣ R^74) (pr : 0 < R) : radical x ≤ R := by
  have sub : x.primeFactors ⊆ R.primeFactors := by
    intro p hp
    obtain ⟨r,d,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨r,r.dvd_of_dvd_pow (dvd_trans d h),pr.ne'⟩
  exact Nat.le_of_dvd pr (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
    (Nat.prod_primeFactors_dvd R))

private theorem u42 : (U 1 2 42).natAbs = 802165 := by
  have h : (pair 1 2 42).1.natAbs = 802165 := by decide +kernel
  rw [pair_ok] at h
  exact h

private theorem o42 : old 1 2 42 (factors 42) = 18655 := by
  have e : factors 42 = [2,3,7] := by decide +kernel
  rw [e]
  decide +kernel

private theorem ok : Admissible 1 2 := by decide +kernel

private theorem v42 : (V 1 2 42).natAbs = 3617721 := by
  have h := (powerPair ok (by decide : 0 < 42)).2.2
  have eq : V 1 2 42 ^ 2 = (1^2-4*2) * U 1 2 42 ^ 2 + 4*2^42 :=
    sub_eq_iff_eq_add.mp h
  have h' : (U 1 2 42)^2 = 802165^2 := by
    rw [← Int.natAbs_sq, u42]; rfl
  rw [h'] at eq
  have e : (V 1 2 42).natAbs ^ 2 = 3617721^2 := by
    rw [← Int.natAbs_pow,eq]
    decide
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) e

private theorem hit : NewPrime 1 2 42 := by
  apply new_prime (by decide)
  have pr : LayerPrimitive.Prime 43 := Nat.prime_def.mp (by decide)
  have d : ¬ (43:ℤ) ∣ 1^2 - 4*2 := by decide
  have h : (43:ℤ) ∣ U 1 2 42 := cast_dvd.mp (by rw [u42]; decide)
  refine ⟨43,pr,d,(maximal (by decide) pr d h).mpr ?_,h,
    mt intpow.mpr (by rw [u42]; decide)⟩
  intro q hq qn
  have no : ¬ 43 ∣ old 1 2 42 (factors 42) := by rw [o42]; decide
  exact fun bad => no (dvd_trans (cast_dvd.mpr bad)
    (mem_old ((factors_complete (by decide : 0 < 42) q).mpr ⟨hq,qn⟩)))

/-- Simultaneous strict quality and radical budget, even with a simple new prime. -/
theorem strictMargin :
    let v := (V 1 2 42).natAbs
    let u := (U 1 2 42).natAbs
    let o := old 1 2 42 (factors 42)
    let a := 7*u^2
    let b := v^2
    let c := 4*2^42
    let M := (2*v*2*7)^2 * (o*u)
    Admissible 1 2 ∧ NewPrime 1 2 42 ∧ a+b=c ∧ a.Coprime b ∧
      radical (a*b*c)^14 < c^13 ∧ radical (a*b*c)^2 ≤ M ∧ M < c^2 ∧
      ¬ radical (a*b*c)^2 ∣ M := by
  rw [u42,v42,o42]
  dsimp only
  have r : radical ((7*802165^2)*(3617721^2)*(4*2^42)) ≤ 1934672777310 :=
    rad_upper (by decide +kernel) (by decide)
  refine ⟨ok,hit,by decide,by decide,(Nat.pow_le_pow_left r 14).trans_lt (by decide),
    (Nat.pow_le_pow_left r 2).trans (by decide),by decide,?_⟩
  have p : 43 ∈ ((7*802165^2)*(3617721^2)*(4*2^42):ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩
  have dr : 43 ∣ radical ((7*802165^2)*(3617721^2)*(4*2^42)) :=
    Finset.dvd_prod_of_mem id p
  exact fun h => (by decide : ¬ 43^2 ∣ ((2*3617721*2*7)^2 * (18655*802165):ℕ))
    (dvd_trans (pow_dvd_pow_of_dvd dr _) h)
#print axioms strictMargin

private theorem u36 : (U 1 (-4) 36).natAbs = 123280631024265 := by
  have h : (pair 1 (-4) 36).1.natAbs = 123280631024265 := by decide +kernel
  rw [pair_ok] at h
  exact h

private theorem o36 : old 1 (-4) 36 (factors 36) = 1623801465 := by
  have e : factors 36 = [2,3] := by decide +kernel
  rw [e]
  decide +kernel

private theorem ok2 : Admissible 1 (-4) := by decide +kernel

private theorem v36 : (V 1 (-4) 36).natAbs = 508299081886897 := by
  have h := (powerPair ok2 (by decide : 0 < 36)).2.2
  have eq : V 1 (-4) 36 ^ 2 = (1^2-4*(-4)) * U 1 (-4) 36 ^ 2 + 4*(-4)^36 :=
    sub_eq_iff_eq_add.mp h
  have h' : (U 1 (-4) 36)^2 = 123280631024265^2 := by
    rw [← Int.natAbs_sq, u36]; rfl
  rw [h'] at eq
  have e : (V 1 (-4) 36).natAbs ^ 2 = 508299081886897^2 := by
    rw [← Int.natAbs_pow,eq]
    decide
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) e

private theorem budgets {a b c M B : ℕ} (t : ℕ) (ht : 0 < t) (h : a*b*c ∣ t^74)
    (e : t^12 < c^11) (f : t^2 ≤ M) (g : M < c^2) (j : t^4 ≤ B) (k : B < c^4) :
    radical (a*b*c)^12 < c^11 ∧ radical (a*b*c)^2 ≤ M ∧ M < c^2 ∧
    radical (a*b*c)^4 ≤ B ∧ B < c^4 := by
  have r := rad_upper h ht
  exact ⟨(Nat.pow_le_pow_left r 12).trans_lt e,(Nat.pow_le_pow_left r 2).trans f,g,
    (Nat.pow_le_pow_left r 4).trans j,k⟩

/-- Even the normalized budget can be strictly below c^4 simultaneously. -/
theorem bothMargins :
    let v : ℕ := 508299081886897
    let u : ℕ := 123280631024265
    let o : ℕ := 1623801465
    let a := 4*4^36
    let b := 17*u^2
    let c := v^2
    let M := (2*v*4*17)^2 * (o*u)
    let B := 64*c^3*4^4*17^3*o^2
    Admissible 1 (-4) ∧ HasWitness 1 (-4) 36 ∧ (V 1 (-4) 36).natAbs = v ∧
      (U 1 (-4) 36).natAbs = u ∧ old 1 (-4) 36 (factors 36) = o ∧ a+b=c ∧ a.Coprime b ∧
      radical (a*b*c)^12 < c^11 ∧ radical (a*b*c)^2 ≤ M ∧ M < c^2 ∧
      radical (a*b*c)^4 ≤ B ∧ B < c^4 := by
  have hw : HasWitness 1 (-4) 36 := by
    apply certifyGap 1 (-4) 36 2 159 <;> decide +kernel
  refine ⟨ok2,hw,v36,u36,o36,by decide,by decide,?_⟩
  apply budgets 593304559503876675153368670 <;> decide +kernel
#print axioms bothMargins
end Granville.MarginAudit
