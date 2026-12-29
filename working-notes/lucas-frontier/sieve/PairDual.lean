import PairFits
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Two directional affine tests for the original floor equations.

For any finite set of target labels, infeasibility of every odd mixture
is equivalent to one row sum vanishing on all position columns and
equal to one on every target column of the family. The last section
uses this duality with a residue fixed at either prime.
-/
namespace FirstPrimes.PairSpan.Affine
open Finset
variable {p s a l r d : ℕ} {F : Finset ℕ}

/-- The row set, without duplicates. -/
abbrev Index (p s : ℕ) := ↥((tests p s).toFinset)

/-- Only unit positions modulo ps are variables of the system. -/
def locations (p s : ℕ) := (range (p*s)).filter fun j => j.gcd (p*s) = 1

/-- Feasibility of a mixture of odd total weight in the chosen family. -/
def Feasible (p s a : ℕ) (F : Finset ℕ) : Prop :=
  ∃ X L : ℕ → Bit, (∑ l ∈ F, L l) = 1 ∧ ∀ t ∈ tests p s,
    (∑ j ∈ locations p s, (entry a j t : Bit) * X j) =
    ∑ l ∈ F, (target p s l t : Bit) * L l

/-- A single sum of row equations contradicting the entire family. -/
def Certificate (p s a : ℕ) (F : Finset ℕ) : Prop :=
  ∃ w : Index p s → Bit,
    (∀ j ∈ locations p s, (∑ t, w t * (entry a j t.val : Bit)) = 0) ∧
    ∀ l ∈ F, (∑ t, w t * (target p s l t.val : Bit)) = 1

/-- Finite families of linear forms suffice even on an infinite dimensional
domain. Here only finitely many coordinates are used. -/
theorem alternative {V ι : Type} [AddCommGroup V] [Module Bit V] [Fintype ι]
    (R : ι → V →ₗ[Bit] Bit) (Q : V →ₗ[Bit] Bit) :
    (¬ ∃ x, Q x = 1 ∧ ∀ i, R i x = 0) ↔ ∃ w : ι → Bit, ∑ i, w i • R i = Q := by
  constructor
  · intro h
    apply (Submodule.mem_span_range_iff_exists_fun Bit).mp
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    rw [Submodule.mem_iInf] at hx
    rw [LinearMap.mem_ker]
    by_contra q
    have nonzero : ∀ b : Bit, b ≠ 0 → b = 1 := by decide
    exact h ⟨x,nonzero _ q,fun i => LinearMap.mem_ker.mp (hx i)⟩
  · rintro ⟨w,eq⟩ ⟨x,hx,e⟩
    rw [← eq,LinearMap.sum_apply] at hx
    simp [LinearMap.smul_apply,e] at hx

abbrev Vars := (ℕ → Bit) × (ℕ → Bit)

/-- The two parts of the row are added since bits have characteristic two. -/
def row (p s a : ℕ) (F : Finset ℕ) (t : Index p s) : Vars →ₗ[Bit] Bit where
  toFun x := (∑ j ∈ locations p s, (entry a j t.val : Bit) * x.1 j) +
    ∑ l ∈ F, (target p s l t.val : Bit) * x.2 l
  map_add' x y := by simp [mul_add,sum_add_distrib];ring
  map_smul' b x := by simp [smul_eq_mul,mul_add,mul_sum,mul_left_comm]

def weight (F : Finset ℕ) : Vars →ₗ[Bit] Bit where
  toFun x := ∑ l ∈ F, x.2 l
  map_add' x y := by simp [sum_add_distrib]
  map_smul' b x := by simp [smul_eq_mul,mul_sum]

theorem feasible_iff :
    Feasible p s a F ↔ ∃ x : Vars, weight F x = 1 ∧ ∀ t, row p s a F t x = 0 := by
  constructor
  · rintro ⟨X,L,h,e⟩
    refine ⟨(X,L),h,fun t => ?_⟩
    simp only [row,LinearMap.coe_mk,AddHom.coe_mk,e _ (List.mem_toFinset.mp t.property),twice]
  · rintro ⟨⟨X,L⟩,h,e⟩
    refine ⟨X,L,h,fun t ht => ?_⟩
    have b := e ⟨t,List.mem_toFinset.mpr ht⟩
    simp only [row,LinearMap.coe_mk,AddHom.coe_mk] at b
    exact (show ∀ u v : Bit, u+v=0 → u=v by decide) _ _ b

theorem row_sum (w : Index p s → Bit) (x : Vars) :
    (∑ t, w t • row p s a F t) x =
      (∑ j ∈ locations p s, (∑ t, w t * (entry a j t.val : Bit)) * x.1 j) +
      ∑ l ∈ F, (∑ t, w t * (target p s l t.val : Bit)) * x.2 l := by
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,row,LinearMap.coe_mk,
    AddHom.coe_mk,mul_add,sum_add_distrib,mul_sum,sum_mul,mul_assoc]
  exact congrArg₂ (· + ·) sum_comm sum_comm

/-- Exact affine duality for the floor matrix. No primality, rank,
nonsingularity, or nonemptiness assumption is needed. -/
theorem certificate_iff : Certificate p s a F ↔ ¬ Feasible p s a F := by
  rw [feasible_iff,alternative]
  constructor
  · rintro ⟨w,b,c⟩
    refine ⟨w,?_⟩
    apply LinearMap.ext
    intro x
    rw [row_sum]
    have first : (∑ j ∈ locations p s, (∑ t, w t * (entry a j t.val : Bit)) * x.1 j) = 0 :=
      sum_eq_zero fun j h => by rw [b _ h,zero_mul]
    rw [first,zero_add]
    exact sum_congr rfl fun l h => by rw [c _ h,one_mul]
  · rintro ⟨w,eq⟩
    refine ⟨w,?_,?_⟩
    · intro j hj
      let x : Vars := (fun k => if k=j then 1 else 0,0)
      have b := LinearMap.congr_fun eq x
      rw [row_sum] at b
      simpa [x,weight,mul_ite,sum_ite_eq',hj] using b
    · intro l hl
      let x : Vars := (0,fun k => if k=l then 1 else 0)
      have b := LinearMap.congr_fun eq x
      rw [row_sum] at b
      simpa [x,weight,mul_ite,sum_ite_eq',hl] using b

#print axioms certificate_iff

/-- A single attainable target is a feasible odd mixture in every family
containing it. -/
theorem feasible_of_fit {X : ℕ → Bit} (h : Fits p s a l X) (hl : l ∈ F) :
    Feasible p s a F := by
  refine ⟨X,(fun i => if i=l then 1 else 0),?_,?_⟩
  · simp [hl]
  · intro t ht
    rw [locations,sum_filter,h t ht]
    simp [mul_ite,hl]

theorem singleton_iff : Feasible p s a {l} ↔ ∃ X, Fits p s a l X := by
  constructor
  · rintro ⟨X,L,b,h⟩
    rw [sum_singleton] at b
    refine ⟨X,fun t ht => ?_⟩
    have g := h t ht
    rwa [locations,sum_filter,sum_singleton,b,mul_one] at g
  · rintro ⟨X,h⟩
    exact feasible_of_fit h (mem_singleton_self _)

/-- In terms of the cofactor code l, the inverse residue c is inv (p*s) l.
Labels 0 and p*s, which encode the exceptional targets, are not included. -/
def family (p s r d : ℕ) : Finset ℕ :=
  (range (p*s)).filter fun l =>
    0 < l ∧ l.Coprime (p*s) ∧ inv (p*s) l % r = d

/-- A direction survives if any of its families admits an odd mixture. -/
def Survives (p s a r : ℕ) : Prop :=
  ∃ d, 0 < d ∧ d < r ∧ Feasible p s a (family p s r d)

/-- The certificates may use different row sums for each fixed residue. -/
def Blocked (p s a r : ℕ) : Prop :=
  ∀ d, 0 < d → d < r → Certificate p s a (family p s r d)

theorem blocked_iff : Blocked p s a r ↔ ¬ Survives p s a r := by
  simp only [Blocked,Survives,certificate_iff,not_exists,not_and]

/-- The two affine mixtures need not share either the coefficients or
the vectors of unknowns. -/
theorem cross_iff :
    (Blocked p s a p ∨ Blocked p s a s) ↔
    ¬ (Survives p s a p ∧ Survives p s a s) := by
  rw [blocked_iff,blocked_iff]
  exact not_and_or.symm

theorem survives_of_fit {X : ℕ → Bit} (fit : Fits p s a l X)
    (hl : 0<l) (lt : l<p*s) (cl : l.Coprime (p*s)) (hr : 1<r) (div : r ∣ p*s) :
    Survives p s a r := by
  have ci := Nat.Coprime.of_dvd_right div (Recognition.coInv (by omega : 1<p*s) cl)
  refine ⟨inv (p*s) l % r, Nat.pos_of_ne_zero (nonzero_res hr ci), Nat.mod_lt _ (by omega),
    feasible_of_fit fit ?_⟩
  exact mem_filter.mpr ⟨mem_range.mpr lt,hl,cl,rfl⟩

/-- The two-direction criterion suffices for the original ordinary system. -/
theorem no_ordinary (hp : 1<p) (hs : 1<s)
    (block : Blocked p s a p ∨ Blocked p s a s)
    (hl : 0<l) (lt : l<p*s) (cl : l.Coprime (p*s)) (X : ℕ → Bit) :
    ¬ Fits p s a l X := by
  intro fit
  exact cross_iff.mp block
    ⟨survives_of_fit fit hl lt cl hp (dvd_mul_right p s),
     survives_of_fit fit hl lt cl hs (dvd_mul_left s p)⟩

/-- In the two-column formulation, it is the four recognition conditions
*together* that cannot hold under a directional obstruction. -/
theorem no_recognition (pp : p.Prime) (sp : s.Prime) (op : Odd p) (os : Odd s)
    (lt : p<s) (co : p.Coprime s) (cd : d.Coprime s)
    (block : Blocked p s a p ∨ Blocked p s a s) (X : ℕ → Bit) :
    ¬ Recognition.recognized p s d (Recognition.floorRows (p*s) a X p)
      (Recognition.floorRows (p*s) a X s) (Recognition.floorTop co a X) := by
  intro h
  obtain ⟨l,hl,ll,cl,_,fit⟩ := (Recognition.fits_iff pp sp op os lt co cd a X).mpr h
  exact no_ordinary pp.one_lt sp.one_lt block hl ll cl X fit

#print axioms cross_iff
#print axioms no_recognition
end FirstPrimes.PairSpan.Affine
