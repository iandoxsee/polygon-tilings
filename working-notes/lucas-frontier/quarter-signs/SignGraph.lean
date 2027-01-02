import ZeroSign
import PairedTrace

namespace Granville.SignGraph
open Relation

/-- A paired terminal value is the difference of two vertex values. -/
theorem first {R S : Type*} [CommRing R] [AddCommGroup S] (tr : R →+ S)
    (a b c e : R) :
    tr ((a+b)*(c+e)) = tr ((a+b)*c) + tr ((a+b)*e) := by
  rw [mul_add,map_add]

/-- Cross terms in the second terminal value cancel. -/
theorem second {R S : Type*} [CommRing R] [AddCommGroup S] (tr : R →+ S)
    (binary : ∀ z : S, z+z=0) (sq : ∀ z, tr (z^2) = tr z) (x y : R) :
    tr ((y+x^2)*(x+y^2)) = tr (x^3) + tr (y^3) := by
  rw [show (y+x^2)*(x+y^2) = x^3+y^3+(x*y+(x*y)^2) by ring,
    map_add,map_add,map_add,sq,binary,add_zero]

/-- Every good edge forces equality under failure. Adding a small
    list of bridges suffices to reach every prescribed pair.
    The unrestricted observation injectivity is used only through
    its lower bound on the number of distinct paired responses. -/
theorem joint {X I B W J : Type*}
    [Fintype I] [Fintype B] [AddCommGroup W]
    (good : X → X → Prop) (l r : B → X) (a b : J → X)
    (value : X → W)
    (connect : ∀ j, ReflTransGen
      (fun u v => good u v ∨ ∃ i, u = l i ∧ v = r i) (a j) (b j))
    (mask : I → W →+ ZMod 2)
    (distinguish : Function.Injective
      (fun i j => mask i (value (a j) - value (b j))))
    (enough : 2 ^ Fintype.card B < Fintype.card I) :
    ∃ u v, good u v ∧ value u ≠ value v := by
  classical
  by_contra! bad
  let code := fun (i : I) (t : B) => mask i (value (l t) - value (r t))
  have hi : Function.Injective code := by
    intro i k eq
    apply distinguish
    funext j
    let diff := fun u => mask i (value u) - mask k (value u)
    have same : ∀ u v, ReflTransGen
        (fun s t => good s t ∨ ∃ z, s = l z ∧ t = r z) u v → diff u = diff v := by
      intro u v h
      induction h with
      | refl => rfl
      | @tail w z _ edge ih =>
        rw [ih]
        rcases edge with e | ⟨t,rfl,rfl⟩
        · simp only [diff, bad w z e]
        · have hc := congrFun eq t
          simp only [code,map_sub] at hc
          unfold diff
          linear_combination (norm := abel) hc
    have hh := same _ _ (connect j)
    simp only [diff] at hh
    simp only [map_sub]
    linear_combination (norm := abel) hh
  have h := Fintype.card_le_of_injective code hi
  rw [Fintype.card_fun,ZMod.card] at h
  exact (not_lt.mpr h) enough

/-- Enough first-coordinate sign observations can be checked with
    two independent tables of vertex words. -/
theorem split {R : Type*} [CommRing R]
    (x y ac bc ae be : R) :
    x*((ac+be)+(ae+bc))+y*(ac+be) =
    ((x+y)*ac+x*bc) + (x*ae+(x+y)*be) := by ring

/-- Equality propagation along any path, including paths through
    auxiliary vertices outside the original paired tests. -/
theorem path {X W : Type*} (E : X → X → Prop) (v : X → W)
    (u w : X) (h : ReflTransGen E u w) (ne : v u ≠ v w) :
    ∃ i j, E i j ∧ v i ≠ v j := by
  by_contra! bad
  apply ne
  clear ne
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (bad _ _ e)


/-- If Frobenius to the k fixes u^4+u, four repeats fix u.
    The increment is in F4 and fixed after two repeats. -/
theorem periodFour {K : Type*} [Field K] [CharP K 2]
    (s : K →+* K) (h : ∀ a, a^4=a → s (s a) = a)
    (u : K) (fixed : s (u^4+u)=u^4+u) : s (s (s (s u))) = u := by
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  rw [map_add,map_pow] at fixed
  have q : (s u+u)^4=s u+u := by
    linear_combination fixed + (2*(s u)^3*u+3*(s u)^2*u^2+2*s u*u^3+u^4-s u)*two
  have e := h _ q
  rw [map_add,map_add] at e
  have e' := congrArg s e
  rw [map_add,map_add] at e'
  linear_combination e' - e + (s (s u) - u)*two

/-- Degree obstruction as five distinct conjugates in a single fiber.
    A nonconstant rational function of degree at most four supplies
    the fiber hypothesis. -/
theorem orbitBound {K : Type*} [Field K] [CharP K 2]
    (s : K →+* K) (h : ∀ a, a^4=a → s (s a) = a)
    (F : K → K) (comm : ∀ a, F (s a) = s (F a))
    (fibers : ∀ b : K, ∀ a : Fin 5 → K, (∀ i, F (a i) = b) → ¬Function.Injective a)
    (x : K) (distinct : Function.Injective (fun i : Fin 5 =>
      (fun z => s (s (s (s z))))^[i.val] x)) :
    s ((F x)^4 + F x) ≠ (F x)^4+F x := by
  intro fixed
  have e := periodFour s h (F x) fixed
  let g : K → K := fun z => s (s (s (s z)))
  have aux : ∀ n : ℕ, F (g^[n] x) = F x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      unfold g at *
      rw [comm,comm,comm,comm,ih,e]
  exact fibers (F x) _ (fun i => aux i.val) distinct

/-- Existence of a separated pair forces at least half of the labels
    to move the value, using translation by a single mover. -/
theorem half {I W : Type*} [Fintype I] (v : I → W) (base : W)
    (shift : Equiv.Perm I) (moves : ∀ i, v i = base → v (shift i) ≠ base)
    [DecidableEq W] :
    Fintype.card I ≤ 2 * Fintype.card {i // v i ≠ base} := by
  let t : I → Bool × {i // v i ≠ base} := fun i =>
    if h : v i = base then (true,⟨shift i,moves i h⟩) else (false,⟨i,h⟩)
  have inj : Function.Injective t := by
    intro i j eq
    unfold t at eq
    split at eq <;> split at eq <;> simp_all
  have hh := Fintype.card_le_of_injective t inj
  rwa [Fintype.card_prod,Fintype.card_bool] at hh

#print axioms periodFour
#print axioms orbitBound
#print axioms half

#print axioms first
#print axioms second
#print axioms joint
#print axioms split
#print axioms path
end Granville.SignGraph
