module
public import OAI.NumberTheory.ABC.Effective.Fold.PaddedPath
import OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
import OAI.NumberTheory.ABC.Transport.Match

/- Two nested pads with different roles. The small pad supports the original
   folded expansions. The large pad only repairs at the very end.
   Uses and adapts the ideas of openai/math at
   a2bbc6fd79ca59f967fa6599169d1e688ca75185, ABC/Effective/Fold/Encoding
   and PaddedPath (Apache-2.0). -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC Decoder Transport

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {I J : Type} [Fintype I] [Fintype J] {h e V : ℝ}

/-- An arbitrary buffer can be used at the far end, given identity repairs. -/
private theorem amendOver (he : 0 ≤ e) (B : J → G p.s ℤ)
    (repair : ∀ (l : p.primes) {x y : G p.s ℤ}, Tiny V x → Tiny V y →
      reduceHom p.s l x = reduceHom p.s l y →
      IdTrip P l (fun j => B j * x) (fun j => B j * y) h e)
    (x y : p.Label → G p.s ℤ) (target : x none = y none)
    (small : ∀ l : p.primes, Tiny V (x (some l)) ∧ Tiny V (y (some l)) ∧
      reduceHom p.s l (x (some l)) = reduceHom p.s l (y (some l))) :
    FamilyTrip P Subtype.val (fun a j => B j * x a) (fun a j => B j * y a)
      (labelCost 0 h) e := by
  classical
  choose R good rid using fun l => repair l (small l).1 (small l).2.1 (small l).2.2
  refine ⟨fun a => a.elim 1 R, ?_, fun l => (rid l).trans (red_one l.val).symm⟩
  rintro (_ | l)
  · apply Good.one
    simp [target]
    positivity
  · exact good l

/-- Both directions from a repeated small pad to the folded far list. -/
private theorem smallExcursion (S : Pad p P L)
    {x y : I → G p.s ℤ} {cost : p.Label → ℝ} {err : ℝ}
    (hx : ∀ i, Tiny (p.X ^ 10) (x i)) (ride : S.routing.ride x y cost err) :
    let start := fun (_ : p.Label) (i : I × S.I) => S.mask i.2
    let far := fun (a : p.Label) (i : I × S.I) => S.enc a (y i.1) i.2
    FamilyTrip P Subtype.val start far (connectorCost p + cost) (connectorLeak p + err) ∧
    FamilyTrip P Subtype.val far start (cost + connectorCost p) (err + connectorLeak p) := by
  intro start far
  have f := FoldRide.forward ride 1
  have b := FoldRide.backward ride 1
  unfold encode at f b
  simp only [one_mul] at f b
  have fits (i : I) : FitsLabel (p := p) (fun _ => x i) := fun _ => ⟨hx i, rfl⟩
  constructor
  · refine FamilyTrip.trans (FamilyTrip.batch fun i => ?_) f
    rw [← zero_add (connectorCost p)]
    exact (FamilyTrip.of_match P (S.match_small (hx i)) (fun _ => id)).trans (S.to_enc (fits i))
  · refine FamilyTrip.trans b (FamilyTrip.batch fun i => ?_)
    rw [← add_zero (connectorCost p)]
    exact (S.of_enc (fits i)).trans
      (FamilyTrip.of_match P (S.match_small (hx i)).symm (fun _ => id))

/-- Keep the standard pad S unmodified. After a single target match and a
    repair over B, the output is a common left factor times the desired
    node mask at each label. The reverse trip works without inverting any
    transport matrices. -/
theorem nestedPads (S : Pad p P L) (B : J → G p.s ℤ)
    {x g : I → G p.s ℤ} {cost : p.Label → ℝ} {err boundary mismatch : ℝ}
    (hx : ∀ i, Tiny (p.X ^ 10) (x i)) (ride : S.routing.ride x g cost err)
    (stable : ∀ k, Match B (fun j => B j * S.mask k) boundary)
    (he : 0 ≤ e)
    (repair : ∀ (l : p.primes) {z w : G p.s ℤ}, Tiny V z → Tiny V w →
      reduceHom p.s l z = reduceHom p.s l w →
      IdTrip P l (fun j => B j * z) (fun j => B j * w) h e)
    (u : p.Label → G p.s ℤ)
    (matchFar : Match g (fun i => g i * u none) mismatch)
    (congr : ∀ l : p.primes, reduceHom p.s l (u (some l)) = reduceHom p.s l (u none))
    (small : ∀ (i : I) k (l : p.primes),
      Tiny V (S.mask k * reduce l (g i * u none)) ∧
      Tiny V (S.mask k * reduce l (g i) * u (some l))) :
    let src := fun (_ : p.Label) (z : (I × S.I) × J) => B z.2
    let dst := fun (a : p.Label) (z : (I × S.I) × J) =>
      B z.2 * (S.enc a (g z.1.1) z.1.2 * u a)
    let c := connectorCost p + cost + labelCost 0 h
    let d := boundary + (connectorLeak p + (err + mismatch)) + e
    FamilyTrip P Subtype.val src dst c d ∧ FamilyTrip P Subtype.val dst src c d := by
  intro src dst c d
  have r : FoldRide P Subtype.val S.enc x (fun i => g i * u none) cost (err + mismatch) := by
    simpa only [add_zero] using (FoldRide.trans ride (FoldRide.of_match matchFar))
  obtain ⟨f,b⟩ := smallExcursion S hx r
  let mid := fun (_ : p.Label) (z : (I × S.I) × J) => B z.2 * S.mask z.1.2
  let far := fun (a : p.Label) (z : (I × S.I) × J) =>
    B z.2 * S.enc a (g z.1.1 * u none) z.1.2
  have enter : FamilyTrip P Subtype.val src mid 0 boundary :=
    FamilyTrip.batch fun i => FamilyTrip.of_match P (stable i.2) (fun _ => id)
  have leave : FamilyTrip P Subtype.val mid src 0 boundary :=
    FamilyTrip.batch fun i => FamilyTrip.of_match P (stable i.2).symm (fun _ => id)
  have f' : FamilyTrip P Subtype.val mid far (connectorCost p + cost)
      (connectorLeak p + (err + mismatch)) :=
    FamilyTrip.batch_right fun j => f.leftTranslate (fun _ => B j)
  have b' : FamilyTrip P Subtype.val far mid (cost + connectorCost p)
      (err + mismatch + connectorLeak p) :=
    FamilyTrip.batch_right fun j => b.leftTranslate (fun _ => B j)
  let X (i : I × S.I) (a : p.Label) := S.enc a (g i.1 * u none) i.2
  let Y (i : I × S.I) (a : p.Label) := S.enc a (g i.1) i.2 * u a
  have tg (i) : X i none = Y i none := by simp [X, Y, Pad.enc, rep, mul_assoc]
  have eq (i) (l : p.primes) :
      reduceHom p.s l (X i (some l)) = reduceHom p.s l (Y i (some l)) := by
    simp only [X, Y, Pad.enc, rep, map_mul, reduceHom_reduce, congr, mul_assoc]
  have go : FamilyTrip P Subtype.val far dst (labelCost 0 h) e :=
    FamilyTrip.batch fun i => amendOver he B repair (X i) (Y i) (tg i)
      (fun l => ⟨(small i.1 i.2 l).1, (small i.1 i.2 l).2, eq i l⟩)
  have back : FamilyTrip P Subtype.val dst far (labelCost 0 h) e :=
    FamilyTrip.batch fun i => amendOver he B repair (Y i) (X i) (tg i).symm
      (fun l => ⟨(small i.1 i.2 l).2, (small i.1 i.2 l).1, (eq i l).symm⟩)
  constructor
  · simpa only [zero_add] using (enter.trans f').trans go
  · refine ((back.trans b').trans leave).mono ?_ ?_
    · unfold c
      rw [add_zero]
      exact le_of_eq (by ac_rfl)
    · unfold d
      exact le_of_eq (by ac_rfl)

#print axioms nestedPads
end OAI.NumberTheory.ABC.Effective.Fold
