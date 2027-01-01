module
public import SimultaneousTurn
public import NestedPads
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Decoder ABC.Effective ABC.Effective.Fold NumberField OAI.LinearAlgebra
open Vojta.Unbounded.LinearForms Vojta.Unbounded.LinearForms.HorizontalPacket
open Vojta.Unbounded.LinearForms.Central Vojta.Unbounded.LinearForms.AlgebraicTransport

variable {s d : ℕ} [NeZero s] [NeZero d] {K R : Type} [Field K] [CharZero K] [CommRing R]
    [Algebra (𝓞 K) R] {C I L : Type} [Fintype C] [Fintype I]
    {P : Families d s} {h e : ℝ}

abbrev zmap (A : Type) [CommRing A] : G d ℤ →* G d A := Unitriangular.map (Int.castRingHom A)

omit [CharZero K] in
theorem descendTurn (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]
    {v : C → G d ℤ} {y : 𝓞 K} {A : Matrix C C (𝓞 K)}
    (go : Good K P (zmap R ∘ v)
      (fun c => central d (algebraMap (𝓞 K) R y) * zmap R (v c)) A h e) :
    Good K P (zmap (𝓞 K) ∘ v)
      (fun c => central d y * zmap (𝓞 K) (v c)) A h e := by
  apply Good.delocalize (R := R) u hu
  have comp : (algebraMap (𝓞 K) R).comp (Int.castRingHom (𝓞 K)) = Int.castRingHom R :=
    Subsingleton.elim _ _
  simpa only [Function.comp_def, map_mul, map_central, zmap, ← Unitriangular.map_comp, comp] using go

omit [CharZero K] in
private lemma congrMul {r : 𝓞 K} {X X' Y Y' : Matrix I I (𝓞 K)}
    (hx : ∀ i j, r ∣ X i j - X' i j) (hy : ∀ i j, r ∣ Y i j - Y' i j) :
    ∀ i j, r ∣ (X * Y) i j - (X' * Y') i j := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro k _
  rw [show X i k * Y k j - X' i k * Y' k j =
    (X i k - X' i k) * Y k j + X' i k * (Y k j - Y' k j) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (hx i k) _) (dvd_mul_of_dvd_right (hy k j) _)

omit [CharZero K] [Fintype I] in
private lemma congrInt {l : ℕ} {X Y : Matrix I I ℤ} (h : Transport.red l X = Transport.red l Y) :
    ∀ i j, (l : 𝓞 K) ∣ X.map (Int.castRingHom (𝓞 K)) i j - Y.map (Int.castRingHom (𝓞 K)) i j := by
  intro i j
  have he : (X i j : ZMod l) = Y i j := congrFun (congrFun h i) j
  simpa using map_dvd (Int.castRingHom (𝓞 K)) ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he.symm)

/-- Compose congruent integer transports around one shared algebraic matrix. -/
theorem familySweep {modulus : L → ℕ} {x : C × I → G d ℤ}
    {b : Option L → I → G d ℤ} {v : Option L → C → G d ℤ}
    {y : Option L → 𝓞 K} {c : Option L → ℝ} {err : ℝ}
    (go : FamilyTrip P.onInt modulus (fun _ => x)
      (fun l j => b l j.2 * v l j.1) c err)
    (back : FamilyTrip P.onInt modulus (fun l j => b l j.2 * v l j.1)
      (fun _ => x) c err)
    {A : Matrix C C (𝓞 K)}
    (turn : ∀ l, Good K P (zmap (𝓞 K) ∘ v l)
      (fun j => central d (y l) * zmap (𝓞 K) (v l j)) A h e) :
    ∃ W : Option L → Matrix (C × I) (C × I) (𝓞 K),
      (∀ l, Good K P (zmap (𝓞 K) ∘ x)
        (fun j => zmap (𝓞 K) (x j) * central d (y l)) (W l)
          (2 * c l + h) (2 * err + e)) ∧
      ∀ l i j, (modulus l : 𝓞 K) ∣ W none i j - W (some l) i j := by
  classical
  obtain ⟨F,gf,cf⟩ := go
  obtain ⟨B,gb,cb⟩ := back
  let U : Matrix (C × I) (C × I) (𝓞 K) := Matrix.blockDiagonal fun _ => A
  refine ⟨fun l => (B l).map (Int.castRingHom _) * (U * (F l).map (Int.castRingHom _)), ?_, ?_⟩
  · intro l
    let w := fun j : C × I => zmap (𝓞 K) (b l j.2 * v l j.1)
    have middle : Good K P w (fun j => central d (y l) * w j) U h e := by
      apply Good.blockDiagonal
      intro i
      have eq (j : C) : central d (y l) * w (j,i) =
          zmap (𝓞 K) (b l i) * (central d (y l) * zmap (𝓞 K) (v l j)) := by
        simp only [w, map_mul, ← mul_assoc, central_comm d (y l) (zmap (𝓞 K) (b l i))]
      simp only [eq]
      simpa only [w, map_mul, Function.comp_apply] using
        (turn l).leftTranslate (zmap (𝓞 K) (b l i))
    have ret := (Good.of_int K (𝓞 K) (gb l)).leftTranslate (central d (y l))
    have result := ((Good.of_int K (𝓞 K) (gf l)).trans middle).trans ret
    have eq (j : C × I) : zmap (𝓞 K) (x j) * central d (y l) = central d (y l) * zmap (𝓞 K) (x j) :=
      (central_comm d _ _).symm
    simp only [eq]
    exact result.mono (by linarith) (by linarith)
  · intro l
    exact congrMul (congrInt (cb l).symm) (congrMul (X := U) (X' := U)
      (fun i j => by rw [sub_self]; exact dvd_zero _) (congrInt (cf l).symm))

#print axioms descendTurn
#print axioms familySweep
end OAI.NumberTheory.Lucas
