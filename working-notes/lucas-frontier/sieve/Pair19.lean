import PairInverse
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A local certificate at 19, with no bound on the other primes. -/
namespace FirstPrimes.PairSpan
open Finset
def cert19 : ℕ → List ℕ
  | 0 => [2, 18]
  | 1 => [4, 5, 9, 10, 11, 12, 16, 17]
  | 2 => [6, 7, 14, 15]
  | 3 => [5, 7, 8, 10, 11, 13, 14, 16]
  | 4 => [7, 14]
  | 5 => [2, 8, 9]
  | 6 => [10, 11]
  | 7 => [5, 7, 9, 12, 14, 16]
  | 8 => [7, 9, 10, 11, 12, 14]
  | 9 => [10]
  | 10 => [7, 9, 10, 11, 12, 14]
  | 11 => [5, 7, 9, 12, 14, 16]
  | 12 => [10, 11]
  | 13 => [2, 8, 9]
  | 14 => [7, 14]
  | 15 => [5, 7, 8, 10, 11, 13, 14, 16]
  | 16 => [6, 7, 14, 15]
  | 17 => [4, 5, 9, 10, 11, 12, 16, 17]
  | 18 => [2, 18]
  | _ => []

def rhs19 (b u : ℕ) := high 19 (inv 19 (b*u)) + high 19 (inv 19 b)
def good19 (a b : ℕ) :=
  let rs := cert19 a
  rs.all (fun u => decide (1<u ∧ u<19 ∧ u.Coprime 19)) &&
  (List.range 19).all (fun j => j.gcd 19 != 1 ||
    (rs.map (fun u => entry a j (19,u))).sum%2 == 0) &&
  (rs.map (rhs19 b)).sum%2 == 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem certificate19 : ∀ a : Fin 19, good19 a 3 && good19 a 16 := by
  decide +kernel

private theorem swap19 (rs : List ℕ) (f : ℕ → ℕ → Bit) :
    (rs.map fun u => ∑ j ∈ range 19, f u j).sum =
      ∑ j ∈ range 19, (rs.map fun u => f u j).sum := by
  induction rs with
  | nil => simp
  | cons u rs ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

theorem obstruction19 {a b : ℕ} (ha : a<19) (hb : b=3 ∨ b=16) (x : ℕ → Bit) :
    ¬ ∀ u, 1<u → u<19 → u.Coprime 19 →
      (∑ j ∈ range 19, if j.gcd 19=1 then (entry a j (19,u):Bit)*x j else 0) =
        (rhs19 b u:Bit) := by
  intro fit
  have hc := Bool.and_eq_true _ _ |>.mp (certificate19 ⟨a,ha⟩)
  have hg : good19 a b = true := by rcases hb with rfl|rfl;exact hc.1;exact hc.2
  simp only [good19,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.or_eq_true,bne_iff_ne,List.mem_range] at hg
  let rs := cert19 a
  have one : (rs.map fun u => (rhs19 b u:Bit)).sum = 1 := by
    have v := congrArg (fun n : ℕ => (n : Bit)) hg.2
    simpa only [ZMod.natCast_mod,Nat.cast_list_sum,List.map_map,
      Function.comp_def,Nat.cast_one] using v
  let f (u j : ℕ) := if j.gcd 19=1 then (entry a j (19,u):Bit)*x j else 0
  have eq : (rs.map fun u => ∑ j ∈ range 19, f u j) = rs.map fun u => (rhs19 b u:Bit) := by
    apply List.map_congr_left
    intro u hu
    obtain ⟨lo,hi,co⟩ := hg.1.1 u hu
    exact fit u lo hi co
  have z : (∑ j ∈ range 19, (rs.map fun u => f u j).sum) = 0 := by
    apply sum_eq_zero
    intro j hj
    by_cases c : j.gcd 19 = 1
    · have v := congrArg (fun n : ℕ => (n:Bit)) ((hg.1.2 j (mem_range.mp hj)).resolve_left (not_not.mpr c))
      simp only [ZMod.natCast_mod,Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_zero] at v
      simp only [f,c,↓reduceIte,List.sum_map_mul_right,rs,v,zero_mul]
    · simp [f,c]
  rw [← swap19,eq,one] at z
  exact one_ne_zero z
#print axioms obstruction19

theorem unbounded19 {h q : ℕ} (oh : Odd h) (sf : Squarefree h) (dh : 19 ∣ h)
    (hb : (h/19)%19=3 ∨ (h/19)%19=16)
    (hq : 2<q) (ph : Phase h q) (k : ℕ) :
    ¬ ∀ u, 1<u → u<19 → u.Coprime 19 →
       ∃ t, t%2=0 ∧ 1+t*q ≡ u [MOD 19] ∧
         ∑ i ∈ range (k+1), raw h q 19 t i =
           rawPair 1 q (h/19) t + rawPair 19 q (h/19) t := by
  intro fit
  apply obstruction19 (Nat.mod_lt (k/q) (by decide : 0<19)) hb (counts h q k 19)
  intro u hu hi cu
  obtain ⟨t,te,ht,e⟩ := fit u hu hi cu
  have bd := Nat.div_mul_cancel dh
  have dv : h/19 ∣ h := ⟨19,bd.symm⟩
  have big : 1<h/19 := by omega
  have cop := Nat.coprime_of_squarefree_mul (by rw [bd];exact sf : Squarefree (h/19*19))
  have sg : ∃ neg, Sign neg q (h/19*19) := by
    rw [bd]
    rcases direction ph (dvd_refl h) with s|s
    · exact ⟨false,s⟩
    · exact ⟨true,s⟩
  obtain ⟨neg,hs⟩ := sg
  have cq (d : ℕ) (hd : d ∣ h) := (Nat.coprime_of_mul_modEq_one q (square ph hd)).symm
  rw [← common_counts ph (by omega) (by decide : 0<19) dh (by decide : 1<19)
    (dvd_refl _) (by decide) hu cu te ht k,e,one_pair hq (cq _ dv),zero_add]
  exact ordinary hs hq (by decide) (oh.of_dvd_nat dv) (by decide) (cq _ dh) cop cu ht big
    (Nat.mod_mod _ _).symm

#print axioms unbounded19
end FirstPrimes.PairSpan
