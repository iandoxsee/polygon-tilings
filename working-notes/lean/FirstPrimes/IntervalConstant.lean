import FirstPrimes.FloorBoundary

namespace FirstPrimes.IntervalConstant
open FirstPrimes.SawMove FirstPrimes.IntervalSum FirstPrimes.SieveInterval
open FirstPrimes.TransferBits FirstPrimes.FloorBoundary FirstPrimes.VanishingBridge Finset

theorem progression (m v : ℕ) :
    2*(∑ i ∈ range m, ((i:ℚ)-v/2)) = (m:ℚ)*(m-1-v) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,mul_add,ih,Nat.cast_succ];ring

theorem base (v : ℕ) (odd : Odd v) (no : ¬ 3 ∣ v) :
    ∃ z : ℤ, v*sift v [] 1 = 2*(z:ℚ) := by
  obtain ⟨m,hm⟩ := odd
  have pos : (0:ℚ) < v := by exact_mod_cast (show 0<v by omega)
  let f (i : ℕ) := (i:ℚ)-v/2
  have eq : v*sift v [] 1 = (∑ i ∈ range (m+1), f i) - ∑ i ∈ range (v/6+1), f i := by
    have hi : (range v).filter (window v) = range (m+1) \ range (v/6+1) := by
      ext i
      simp only [mem_filter,mem_range,window,mem_sdiff]
      omega
    have hf : (range v).filter (fun i => ([] : List ℕ).prod.Coprime i) = range v := by
      ext i;rw [mem_filter];exact and_iff_left (Nat.coprime_one_left i)
    rw [sift,hf,show (∑ i ∈ range v, strip v 1 i) =
        ∑ i ∈ range v with window v i, IntervalSum.val v 1 i from (sum_filter (window v) (IntervalSum.val v 1)).symm,mul_sum]
    rw [← sum_sdiff_eq_sub (show range (v/6+1) ⊆ range (m+1) by
        intro i h;rw [mem_range] at *;omega),← hi]
    apply sum_congr rfl
    intro i h
    obtain ⟨lt,hw⟩ := mem_filter.mp h
    have hn : (0:ℚ) < i := by unfold window at hw;exact_mod_cast (show 0 < i by omega)
    have ht : (i:ℚ)/v < 1 := by rw [div_lt_iff₀ pos,one_mul];exact_mod_cast mem_range.mp lt
    rw [IntervalSum.val,Int.cast_one,one_mul,A,Int.fract_eq_self.mpr ⟨by positivity,ht⟩,
       if_neg (by positivity : (i:ℚ)/v ≠ 0),add_zero]
    unfold f
    field_simp
  rw [eq]
  unfold f
  have a := progression (m+1) v
  have b := progression (v/6+1) v
  have cases : (m=3*(v/6) ∧ v=6*(v/6)+1) ∨ (m=3*(v/6)+2 ∧ v=6*(v/6)+5) := by omega
  generalize v/6 = r at *
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨-((r:ℤ)^2),?_⟩
    push_cast at *
    linear_combination a/2-b/2
  · refine ⟨-((r:ℤ)+1)^2,?_⟩
    push_cast at *
    linear_combination a/2-b/2

theorem even (v : ℕ) (odd : Odd v) (no : ¬ 3 ∣ v) (ps : List ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p) (nd : ps.Nodup) (dvd : ps.prod ∣ v) :
    ∃ z : ℤ, v*sift v ps 1 = 2*(z:ℚ) := by
  induction ps generalizing v with
  | nil => exact base v odd no
  | cons p ps ih =>
    obtain ⟨pn,nd'⟩ := List.nodup_cons.mp nd
    have pp := hp p (by simp)
    have hp' : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    rw [List.prod_cons] at dvd
    obtain ⟨m,rfl⟩ := dvd
    rw [mul_assoc p] at *
    let w := ps.prod*m
    have d : w ∣ p*w := dvd_mul_left _ _
    obtain ⟨a,ha⟩ := ih (p*w) odd no hp' nd' (dvd_mul_of_dvd_right (dvd_mul_right _ m) p)
    obtain ⟨b,hb⟩ := ih w (Odd.of_dvd_nat odd d) (fun h => no (dvd_trans h d))
      hp' nd' (dvd_mul_right _ m)
    refine ⟨a-p*b,?_⟩
    rw [split_prime _ _ _ pp (away pp pn hp'),mul_sub,ha]
    push_cast
    unfold w at *
    push_cast at *
    linear_combination -(p:ℚ)*hb

theorem zero {k : ℕ} {ps : List ℕ} (l : Level k ps) (no : ¬ 3 ∣ k) :
    boundary k ps 1 = 0 := by
  obtain ⟨z,hz⟩ := even k l.odd no ps (fun p h => (l.hp p h).1) l.nd l.dvd
  obtain ⟨e,h⟩ := exact_weight l (x:=1) (by decide)
  rw [← e,ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨k*z,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [h]
  linear_combination (k:ℚ)*hz

end FirstPrimes.IntervalConstant
