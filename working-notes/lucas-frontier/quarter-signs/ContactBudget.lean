import ContactSieve
import IndexSplit

/-!
Finite weighted implication for one primitive root. Integer units may be
made arbitrarily fine. Height estimates are hypotheses, not proved here.
-/
open LayerPrimitive Lean.Grind CyclotomicOrderSieve IndexSplit
namespace LucasContact

variable {P Q : Int} {k m n H E C : Nat} {L : List Nat}

/-- One good contact, weight in common integer units. Only entries of
multiplicity one need local data. A is a local ring at this place. -/
structure Row (P Q : Int) (k m : Nat) where
  weight : Nat
  mult : Nat
  pos : 0 < mult
  d : Nat
  ℓ : Nat
  A : Type
  inst : CommRing A
  localData : mult = 1 → @Data A inst P Q k m d ℓ

namespace Row

def hit (x : Row P Q k m) (p s : Nat) : Prop :=
  letI := x.inst
  ∃ h : x.mult = 1, let c := x.localData h
                   Div c.place.π (c.g^(k/p) - c.z^s)

noncomputable def rootWeight (p s : Nat) (x : Row P Q k m) : Nat :=
  open Classical in if x.hit p s then x.weight else 0

def simple (x : Row P Q k m) : Nat := if x.mult = 1 then x.weight else 0

def charge (p : Nat) (x : Row P Q k m) : Nat :=
  if x.d ∣ (k/p)*m then x.simple else 0

theorem major (x : Row P Q k m) {p s t : Nat} (pk : p ∣ k)
    (inv : p*s = 1+m*t) : charge p x ≤ rootWeight p s x := by
  letI := x.inst
  unfold charge simple
  split
  · rename_i loss
    split
    · rename_i h
      have hitx : x.hit p s := ⟨h,(x.localData h).prescribed pk loss inv⟩
      unfold rootWeight
      simp [hitx]
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem contact (x : Row P Q k m) (h : x.mult = 1) : Contact P Q k m x.d x.ℓ :=
  ⟨x.A,x.inst,⟨x.localData h⟩⟩

end Row

theorem sumMono {A : Type u} (xs : List A) (f g : A → Nat)
    (h : ∀ x, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a) ih

theorem sumPlus {A : Type u} (xs : List A) (f g : A → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sumFlip {A : Type u} (xs : List A) (ps : List Nat) (f : Nat → A → Nat) :
    (xs.map (fun x => (ps.map (fun p => f p x)).sum)).sum =
      (ps.map (fun p => (xs.map (f p)).sum)).sum := by
  induction xs with
  | nil =>
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.zero_add] using ih
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sumPlus ps (fun p => f p a) (fun p => (xs.map (f p)).sum)).symm

theorem sumMem (f : Nat → Nat) {p : Nat} (h : p ∈ L) : f p ≤ (L.map f).sum := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h
      omega

/-- A stronger endpoint than mere odd multiplicity. -/
def SimpleWitness (P Q : Int) (n : Nat) : Prop :=
  ∃ ℓ : Nat, Prime ℓ ∧ (¬(ℓ:Int) ∣ P^2-4*Q) ∧
    (∀ j, 0 < j → j < n → ¬(ℓ:Int) ∣ U P Q j) ∧
    (ℓ:Int) ∣ U P Q n ∧ ¬(ℓ:Int)^2 ∣ U P Q n

theorem SimpleWitness.hasWitness (w : SimpleWitness P Q n) : HasWitness P Q n := by
  obtain ⟨ℓ,hp,good,first,dvd,ndvd⟩ := w
  exact ⟨ℓ,0,hp,good,first,by simpa [Int.pow_succ] using dvd,ndvd⟩

theorem Contact.primitive {ℓ : Nat} (h : Contact P Q k m (k*m) ℓ) :
    SimpleWitness P Q (k*m) := by
  obtain ⟨_,_,⟨v⟩⟩ := h
  refine ⟨ℓ,v.hp,v.goodΔ,?_,v.exactOne⟩
  exact fun j pos lt bad => Nat.not_le.mpr lt (Nat.le_of_dvd pos ((v.rank j).mp bad))

theorem cover (split : Split n 2 m k L) (bad : ¬SimpleWitness P Q n)
    (x : Row P Q k m) : x.simple ≤ (L.map (fun p => x.charge p)).sum := by
  by_cases h : x.mult = 1
  · have c := x.contact h
    have old : x.d ≠ k*m := by
      intro eq
      rw [eq] at c
      apply bad
      rw [split.eq, Nat.mul_comm]
      exact c.primitive
    obtain ⟨p,hp,pk,free,loss⟩ := oldOrder split.posM split.posK c.order old
    have mem := (split.mem p).mpr ⟨hp,pk,free⟩
    have bound := sumMem (fun q => x.charge q) mem
    change x.charge p ≤ _ at bound
    rwa [show x.charge p = x.simple by simp [Row.charge,loss]] at bound
  · simp [Row.simple,h]

theorem chargeSum (f : Nat → Nat) (h : ∀ p ∈ L, f p ≤ (k/p)*H + 3*H) :
    (L.map f).sum ≤ (L.map (fun p => k/p)).sum * H + 3*L.length*H := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := h p (by simp)
    have h2 := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,
      Nat.add_mul,Nat.mul_one]
    omega

/-- Height bound at a fixed exponent for each missing prime. -/
def RootBounds (xs : List (Row P Q k m)) (L : List Nat) (H : Nat) :=
  ∀ p ∈ L, ∀ s t : Nat, p*s = 1+m*t → s ≤ m →
    (xs.map (Row.rootWeight p s)).sum ≤ (k/p)*H + 3*H

theorem unionBound (split : Split n 2 m k L) (bad : ¬SimpleWitness P Q n)
    {xs : List (Row P Q k m)} (bounds : RootBounds xs L H) :
    2 * (xs.map Row.simple).sum ≤ k*H + 6*L.length*H := by
  have aux := sumMono xs _ _ (cover split bad)
  rw [sumFlip xs L Row.charge] at aux
  have comp : ∀ p ∈ L, (xs.map (Row.charge p)).sum ≤ k/p*H + 3*H := by
    intro p hp
    obtain ⟨pr,pk,free⟩ := (split.mem p).mp hp
    obtain ⟨s,t,st,sm⟩ := invPrime split.posM pr free
    exact Nat.le_trans (sumMono xs _ _ (fun x => x.major pk st)) (bounds p hp s t st sm)
  have h := Nat.le_trans aux (chargeSum _ comp)
  have mass := Nat.mul_le_mul_right H split.mass
  simp only [Nat.mul_assoc] at h mass ⊢
  omega

theorem simpleBound (xs : List (Row P Q k m)) :
    2 * (xs.map Row.weight).sum ≤ (xs.map (fun x => x.mult*x.weight)).sum +
      (xs.map Row.simple).sum := by
  let ys := xs.map (fun x => (x.mult,x.weight))
  have h : ∀ y ∈ ys, 0 < y.1 := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact x.pos
  have b := simpleMass ys h
  simp only [ys, List.map_map, Function.comp_def] at b
  exact b

theorem squareLength (i : Nat) : i*i ≤ 2*2^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    by_cases little : i < 3
    · have : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have big := Nat.mul_le_mul_right i (show 3 ≤ i by omega)
    rw [Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega

theorem countBound (split : Split n 2 m k L) (ceil : k ≤ E^2) :
    L.length ≤ 2*E := by
  have aux := squareLength L.length
  have bound := split.count
  rw [Nat.pow_two] at ceil
  by_cases h : L.length ≤ 2*E
  · exact h
  have gt := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge h) (Nat.lt_of_not_ge h)
  rw [show 2*E*(2*E) = 4*(E*E) by grind] at gt
  omega

/-- Three analytic inputs, allowing slack for conversion to integer weights.
H represents h in the same units as the weights. E is a rounded-up √k.
The first bound uses ε = u = 1/8, radical loss ≤ 34Eh and field cost ≤ 50CEh.
The other two use log 2 ≤ 2h. -/
structure Estimates (xs : List (Row P Q k m)) (L : List Nat) (H E C : Nat) : Prop where
  height : 0 < H
  ceil : k ≤ E^2
  round : E^2 ≤ 4*k
  radical : 8*k*H ≤ 9*((xs.map Row.weight).sum + 35*E*H) + 420*C*E*H
  total : (xs.map (fun x => x.mult*x.weight)).sum ≤ k*H + 3*H
  roots : RootBounds xs L H

theorem obstruction (split : Split n 2 m k L) (bad : ¬SimpleWitness P Q n)
    {xs : List (Row P Q k m)} (h : Estimates xs L H E C) :
    5*k*H ≤ 1800*(C+1)*E*H := by
  have rad := h.radical
  have total := h.total
  have simple := simpleBound xs
  have old := unionBound split bad h.roots
  have size := Nat.mul_le_mul_right H (countBound split h.ceil)
  have pos : 0 < E := by
    by_cases z : E = 0
    · have t := h.ceil
      simp [z] at t
      exact False.elim ((Nat.ne_of_gt split.posK) t)
    omega
  have small := Nat.le_mul_of_pos_left H pos
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at size rad old ⊢
  omega

theorem atIndex (split : Split n 2 m k L) {xs : List (Row P Q k m)}
    (h : Estimates xs L H E C) (large : 4*(720*(C+1))^6 < n) : SimpleWitness P Q n := by
  apply Classical.byContradiction
  intro bad
  exact Nat.not_le.mpr (IndexSplit.budget split h.height h.round large) (obstruction split bad h)

/-- This is the remaining analytic obligation, for one root per split.
It can be used for either a single pair or a family of pairs. -/
def Supply (P Q : Int) (C : Nat) : Prop :=
  ∀ n m k L, Split n 2 m k L → 4*(720*(C+1))^6 < n →
    ∃ (xs : List (Row P Q k m)) (H E : Nat), Estimates xs L H E C

theorem eventual (supply : Supply P Q C) (large : 4*(720*(C+1))^6 < n) :
    SimpleWitness P Q n := by
  obtain ⟨m,k,L,split⟩ := splitIndex (n := n) (t := 2) (by omega) (by decide)
  obtain ⟨_,_,_,h⟩ := supply n m k L split large
  exact atIndex split h large

theorem uniformSimple {admissible : Int → Int → Prop}
    (supply : ∃ C : Nat, ∀ P Q, admissible P Q → Supply P Q C) :
    ∃ n₀ : Nat, ∀ P Q, admissible P Q → ∀ n : Nat, n₀ ≤ n → SimpleWitness P Q n := by
  obtain ⟨c,h⟩ := supply
  exact ⟨4*(720*(c+1))^6 + 1, fun p q hp _ hn => eventual (h p q hp) hn⟩

#print axioms obstruction
#print axioms atIndex
#print axioms eventual
theorem uniform {admissible : Int → Int → Prop}
    (supply : ∃ C : Nat, ∀ P Q, admissible P Q → Supply P Q C) :
    ∃ n₀ : Nat, ∀ P Q, admissible P Q → ∀ n : Nat, n₀ ≤ n → HasWitness P Q n := by
  obtain ⟨n₀,h⟩ := uniformSimple supply
  exact ⟨n₀,fun p q ha i hi => (h p q ha i hi).hasWitness⟩

#print axioms uniformSimple
#print axioms uniform
end LucasContact
