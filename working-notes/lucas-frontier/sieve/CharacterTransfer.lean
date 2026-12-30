import FirstPrimes.FibSampling

/-! Finite differences on the squarefree part of an index. -/
namespace CharacterTransfer
variable {G K : Type*} [CommGroup G] [Field K]

def diff (ps : List G) (f : G → K) (x : G) : K :=
  match ps with
  | [] => f x
  | p :: l => diff l f (x*p) - diff l f x

theorem affine (χ : G →* K) (c b : K) (ps : List G) (h : ps ≠ []) (x : G) :
    diff ps (fun y => c * χ y + b) x =
      c * χ x * (ps.map (fun p => χ p - 1)).prod := by
  induction ps generalizing x with
  | nil => contradiction
  | cons p ps ih =>
    by_cases e : ps = []
    · subst ps
      simp only [diff,map_mul,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
      ring
    rw [diff,ih e,ih e,map_mul,List.map_cons,List.prod_cons]
    ring

theorem survives (χ : G →* K) (c b : K) (hc : c ≠ 0)
    (ps : List G) (h : ps ≠ []) (good : ∀ p ∈ ps, χ p ≠ 1) (x : G) :
    diff ps (fun y => c * χ y + b) x ≠ 0 := by
  rw [affine χ c b ps h]
  have nx : χ x ≠ 0 := by
    intro e
    have t := map_mul χ x x⁻¹
    rw [mul_inv_cancel,map_one,e,zero_mul] at t
    exact one_ne_zero t
  apply mul_ne_zero (mul_ne_zero hc nx)
  clear h
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (good p (by simp)))
      (ih fun a ha => good a (List.mem_cons_of_mem p ha))

theorem cubic (χ : G →* K) (ps : List G) (h : ps ≠ [])
    (rel : ∀ p ∈ ps, χ p - 1 = χ p⁻¹) (x : G) :
    diff ps (fun y => χ y + 1) x = χ (x * ps.prod⁻¹) := by
  have aux := affine χ 1 1 ps h x
  simp only [one_mul] at aux
  rw [aux,map_mul]
  congr 1
  clear h aux
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.prod_cons,List.prod_cons,rel p (by simp),
      ih (fun a ha => rel a (List.mem_cons_of_mem p ha)), mul_inv, map_mul]

#print axioms survives
#print axioms cubic
end CharacterTransfer
