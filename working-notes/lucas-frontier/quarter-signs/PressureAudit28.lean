import Pressure28
import Admissible27

namespace Granville.PressureAudit
open LayerPrimitive ExceptionAudit OAI.NumberTheory.ABC
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private theorem rad_upper {x R : ℕ} (h : x ∣ R^64) (pr : 0 < R) : radical x ≤ R := by
  have sub : x.primeFactors ⊆ R.primeFactors := by
    intro p hp
    obtain ⟨r,d,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨r,r.dvd_of_dvd_pow (dvd_trans d h),pr.ne'⟩
  exact Nat.le_of_dvd pr (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
    (Nat.prod_primeFactors_dvd R))

private theorem u32 : (U 13896 (-1) 32).natAbs = 268895810674284356465949910482450138294474470439342624857841223528279130503162474631173234240045247725110591049107422962626344064 := by
  have h : (pair 13896 (-1) 32).1.natAbs = 268895810674284356465949910482450138294474470439342624857841223528279130503162474631173234240045247725110591049107422962626344064 := by decide +kernel
  rw [pair_ok] at h
  exact h

private theorem ok : Admissible 13896 (-1) := by decide +kernel

private theorem v32 : (V 13896 (-1) 32).natAbs^2 = 3736576223831036949079337894108556450251712404944327693586806324625889318102058748144130881426566687208769485830406826683162488750082^2 := by
  have h := (powerPair ok (by decide : 0 < 32)).2.2
  have eq : V 13896 (-1) 32 ^ 2 = (13896^2-4*(-1)) * U 13896 (-1) 32 ^ 2 + 4*(-1)^32 :=
    sub_eq_iff_eq_add.mp h
  have h' : (U 13896 (-1) 32)^2 = 268895810674284356465949910482450138294474470439342624857841223528279130503162474631173234240045247725110591049107422962626344064^2 := by
    rw [← Int.natAbs_sq, u32]; rfl
  rw [h'] at eq
  rw [← Int.natAbs_pow,eq]
  decide

private theorem bounds {x y : ℕ} (t : ℕ) (ht : 0<t) (h : x ∣ t^64)
    (j : t^48 < y^47) (l : 2^16 * t^24 < y^24) :
    radical x ^ 48 < y ^ 47 ∧ 2^16 * radical x ^ 24 < y^24 := by
  have le := rad_upper h ht
  exact ⟨(Nat.pow_le_pow_left le 48).trans_lt j,
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 24)).trans_lt l⟩

/-- A stress test for the converse of the two logarithmic consequences.
    This pair meets the large coefficient hypothesis. -/
theorem inconclusive :
    let a : ℕ := 1
    let b : ℕ := 3490500469124852884604813460538235417413519007640683057878127791992644096254645790213664330695817341802584310724450517989224376097819972501805672921069220050829193093506825192060607561153876292130848331947202107201973691477544783503422503170896938667478802663751680
    let c : ℕ := 3490500469124852884604813460538235417413519007640683057878127791992644096254645790213664330695817341802584310724450517989224376097819972501805672921069220050829193093506825192060607561153876292130848331947202107201973691477544783503422503170896938667478802663751681
    Admissible 13896 (-1) ∧ HasWitness 13896 (-1) 32 ∧ 2*Real.exp 7 ≤ 13896 ∧
    Nat.totient 32 = 16 ∧ a+b=c ∧ a.Coprime b ∧ RationalTriple.fromLucas 13896 (-1) 32 b a c ∧
    radical (a*b*c)^48 < c^47 ∧ 2^16 * radical (a*b*c)^24 < c^24 := by
  have hw : HasWitness 13896 (-1) 32 := by
    apply certifyGap 13896 (-1) 32 2 983113055972107134069393495775246 <;> decide +kernel
  have high : 2*Real.exp 7 ≤ 13896 := by
    have u : Real.exp 7 ≤ 3^7 := by
      rw [show (7:ℝ) = ↑(7:ℕ) * 1 by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    linarith
  refine ⟨ok,hw,high,by decide +kernel,by decide,by decide,?_,?_⟩
  · unfold RationalTriple.fromLucas
    rw [u32,v32]
    unfold RationalTriple.matchesLucas RationalTriple.places
    decide +kernel
  · apply bounds 2171901380711674785894631990810455058684999384084549254399093857457295807889655464255250682360338585634638251413004508387365946972914410018326783489971449861550730456523007081885921913403307425082954230080685148306959271080581235580769412503235492405479149910 <;> decide +kernel

#print axioms inconclusive
end Granville.PressureAudit
