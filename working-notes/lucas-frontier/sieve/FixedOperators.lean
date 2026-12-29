import FixedOrders
import Mathlib.FieldTheory.Finite.Basic

/-! Odd commuting sums and products detected on fixed vectors.
All operators below act on the original space. -/
namespace FirstPrimes.FixedOdd
open MulAction Module
variable {G H V : Type*} [Group G] [Group H] [AddCommGroup V]
    [DistribMulAction G V] [DistribMulAction H V] [SMulCommClass H G V]
    [Module (ZMod 2) V]

local notation "End₂" => Module.End (ZMod 2) V

/-- If a map is injective on its image and commutes with H, then its
restriction to the fixed vectors detects whether the map is zero. -/
theorem detect_operator [Finite V] (two : IsPGroup 2 H) (f : End₂)
    (comm : ∀ h : H, Commute (action V h) f)
    (regular : ∀ x : V, f (f x) = 0 → f x = 0)
    (triv : ∀ v ∈ fixedPoints H V, f v = 0) : f = 0 := by
  ext x
  change f x = 0
  by_contra bad
  let W := LinearMap.range f
  have stable (h : H) (v : W) : h • (v:V) ∈ W := by
    obtain ⟨w,hw⟩ := LinearMap.mem_range.mp v.2
    apply LinearMap.mem_range.mpr
    refine ⟨h • w,?_⟩
    rw [←hw]
    exact congrArg (fun t : End₂ => t w) (comm h).eq.symm
  letI : SMul H W := ⟨fun h w => ⟨h • (w:V),stable h w⟩⟩
  letI : MulAction H W := Function.Injective.mulAction (M:=H) (fun x : W => (x:V))
    Subtype.val_injective (fun _ _ => rfl)
  let y : W := ⟨f x,LinearMap.mem_range.mpr ⟨x,rfl⟩⟩
  have nz : y ≠ 0 := fun e => bad (congrArg Subtype.val e)
  have dv : 2 ∣ Nat.card W := by
    have eq : addOrderOf y = 2 := addOrderOf_eq_prime (by
      rw [two_nsmul]
      exact Subtype.ext (binary (y:V))) nz
    have hh := addOrderOf_dvd_natCard y
    rw [eq] at hh
    exact hh
  have z : (0:W) ∈ fixedPoints H W :=
    mem_fixedPoints.mpr (fun h => Subtype.ext (smul_zero h : h • (0:V) = 0))
  obtain ⟨v,hv,ne⟩ := two.exists_fixed_point_of_prime_dvd_card_of_fixed_point W dv z
  have inv : (v:V) ∈ fixedPoints H V :=
    mem_fixedPoints.mpr (fun h => congrArg Subtype.val (mem_fixedPoints.mp hv h))
  have e := triv _ inv
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp v.2
  rw [←hw] at e
  exact ne (Subtype.ext ((regular w e).symm.trans hw))

def Repeats (f : End₂) := ∃ t : ℕ, 0 < t ∧ f^(2^t) = f

lemma Repeats.regular {f : End₂} (hf : Repeats f) (x : V) (h : f (f x) = 0) :
    f x = 0 := by
  obtain ⟨t,pos,ht⟩ := hf
  have b : 2 ≤ 2^t := by exact one_lt_pow₀ (show (1:ℕ) < 2 by decide) pos.ne'
  have e := Nat.sub_add_cancel b
  calc
    f x = (f^(2^t)) x := by rw [ht]
    _ = (f^(2^t-2) * f^2) x := by rw [←pow_add,e]
    _ = 0 := by rw [pow_two,Module.End.mul_apply,Module.End.mul_apply,h,map_zero]

lemma multiple {f : End₂} {a : ℕ} (e : f^(2^a)=f) (b : ℕ) : f^(2^(a*b))=f := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,e]

lemma Repeats.mul {f g : End₂} (c : Commute f g) (hf : Repeats f) (hg : Repeats g) :
    Repeats (f*g) := by
  obtain ⟨a,pa,ea⟩ := hf
  obtain ⟨b,pb,eb⟩ := hg
  refine ⟨a*b,Nat.mul_pos pa pb,?_⟩
  rw [c.mul_pow,multiple ea,Nat.mul_comm a b,multiple eb]

lemma square_sum {f g : End₂} (c : Commute f g) :
    (f+g)^2 = f^2+g^2 := by
  rw [pow_two,pow_two,pow_two,add_mul,mul_add,mul_add,c.eq]
  rw [add_assoc,← add_assoc (g*f),binary,zero_add]

lemma addpow {f g : End₂} (c : Commute f g) (n : ℕ) :
    (f+g)^(2^n) = f^(2^n)+g^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_mul,ih,pow_mul,pow_mul,square_sum ((c.pow_left _).pow_right _)]

lemma Repeats.add {f g : End₂} (c : Commute f g) (hf : Repeats f) (hg : Repeats g) :
    Repeats (f+g) := by
  obtain ⟨a,pa,ea⟩ := hf
  obtain ⟨b,pb,eb⟩ := hg
  refine ⟨a*b,Nat.mul_pos pa pb,?_⟩
  rw [addpow c,multiple ea,Nat.mul_comm a b,multiple eb]

lemma repeat_action (g : G) (od : Odd (orderOf g)) : Repeats (action V g) := by
  have c := Nat.coprime_two_left.mpr od
  have p := Nat.totient_pos.mpr (show 0 < orderOf g by obtain ⟨a,ha⟩ := od; omega)
  refine ⟨_,p,?_⟩
  ext x
  rw [iterates,(pow_eq_pow_iff_modEq.mpr (Nat.ModEq.pow_totient c)),pow_one]
  rfl


lemma acts_commute {g k : G} (c : Commute g k) : Commute (action V g) (action V k) := by
  change action V g * action V k = action V k * action V g
  ext x
  change g • k • x = k • g • x
  rw [←mul_smul,c.eq,mul_smul]

lemma acts_with (h : H) (g : G) : Commute (action V h) (action V g) := by
  change action V h * action V g = action V g * action V h
  ext x
  exact smul_comm h g x

/-- The operator 1-g. -/
def diff (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [DistribMulAction G V] (g : G) : Module.End (ZMod 2) V := 1 - action V g

lemma repeat_diff (g : G) (od : Odd (orderOf g)) : Repeats (diff V g) := by
  obtain ⟨t,p,e⟩ := repeat_action (V:=V) g od
  refine ⟨t,p,?_⟩
  have flip (f : End₂) : 1 - f = f - 1 := by
    rw [← neg_sub,neg_eq_of_add_eq_zero_right (binary _)]
  unfold diff
  rw [flip,frobenius,e]

lemma diff_commute {g k : G} (c : Commute g k) : Commute (diff V g) (diff V k) :=
  (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (acts_commute c))

lemma repeat_products (l : List G) (pairs : l.Pairwise Commute)
    (od : ∀ g ∈ l, Odd (orderOf g)) : Repeats (l.map (diff V)).prod := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons g l ih =>
    rw [List.pairwise_cons] at pairs
    rw [List.map_cons,List.prod_cons]
    refine Repeats.mul ?_ (repeat_diff g (od _ (by simp))) (ih pairs.2 (fun k hk =>
      od k (List.mem_cons_of_mem _ hk)))
    apply Commute.list_prod_right
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    exact diff_commute (pairs.1 _ hk)

/-- All binary group-ring operators are sums, with coefficient one
for the selected group elements. Repetitions are harmless. -/
lemma repeat_sums (l : List G) (pairs : l.Pairwise Commute)
    (od : ∀ g ∈ l, Odd (orderOf g)) : Repeats (l.map (action V)).sum := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons g l ih =>
    rw [List.pairwise_cons] at pairs
    rw [List.map_cons,List.sum_cons]
    refine Repeats.add ?_ (repeat_action g (od _ (by simp))) (ih pairs.2 (fun k hk =>
      od k (List.mem_cons_of_mem _ hk)))
    apply Commute.list_sum_right
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    exact acts_commute (pairs.1 _ hk)


variable [Finite V]

/-- Product detection, including the empty product and repeated factors. -/
theorem detect_products (two : IsPGroup 2 H) (l : List G)
    (pairs : l.Pairwise Commute) (od : ∀ g ∈ l, Odd (orderOf g))
    (triv : ∀ v ∈ fixedPoints H V, (l.map (diff V)).prod v = 0) :
    (l.map (diff V)).prod = 0 := by
  refine detect_operator two _ ?_ (repeat_products l pairs od).regular triv
  intro h
  apply Commute.list_prod_right
  intro t ht
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp ht
  exact (Commute.one_right _).sub_right (acts_with h g)

/-- Equality of annihilator tests on V and on its H-fixed vectors.
The list records all terms with nonzero binary coefficient. -/
theorem annihilator_iff (two : IsPGroup 2 H) (l : List G)
    (pairs : l.Pairwise Commute) (od : ∀ g ∈ l, Odd (orderOf g)) :
    (∀ v ∈ fixedPoints H V, (l.map (action V)).sum v = 0) ↔
    (l.map (action V)).sum = 0 := by
  constructor
  · intro triv
    refine detect_operator two _ ?_ (repeat_sums l pairs od).regular triv
    intro h
    apply Commute.list_sum_right
    intro t ht
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp ht
    exact acts_with h g
  · intro e _ _
    rw [e,LinearMap.zero_apply]

#print axioms detect_operator
#print axioms Repeats.regular
#print axioms repeat_products
#print axioms repeat_sums
#print axioms detect_products
#print axioms annihilator_iff
end FirstPrimes.FixedOdd
