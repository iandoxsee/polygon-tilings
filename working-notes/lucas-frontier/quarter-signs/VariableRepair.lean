module
import all OAI.NumberTheory.ABC.Effective.Fold.CongruenceBridge
import OAI.NumberTheory.ABC.Effective.Fold.Encoding

/- Parameterized form of the repair proof from openai/math
   a2bbc6fd79ca59f967fa6599169d1e688ca75185.
   No upper limit on the pad scale L or relation between W and X. -/
namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC Decoder Transport
open scoped Pointwise
open Real (exp log)
open BoxAux Hermite

variable {s q m ν ℓ : ℕ} [NeZero s] {L δ W V a σ : ℝ}
local notation "Idx" => Box s L × Slot m ν

theorem variableRepair
    {P : PacketSys (G s ℤ)} (hP : P.Strong a q)
    (fit : Fits s a σ q m ν) (hl : ℓ.Prime) (hm : m ≤ ℓ)
    (sc : Scales s L δ) (hL : 0 ≤ L) (margin : W ≤ -δ + L)
    (width : (m : ℝ) ≤ exp W) (hV : 0 ≤ V) (vle : V ≤ W)
    (inv : s + wordLength s * (s + V) + V ≤ W)
    {x y : G s ℤ} (hx : Tiny V x) (hy : Tiny V y)
    (eq : reduceHom s ℓ x = reduceHom s ℓ y) :
    let ε := exp (-(δ / 2))
    let cost := 10 * (m : ℝ) * ν * log (2 + m + exp W) + log (1 + (ℓ : ℝ) * m * ν)
    IdTrip P ℓ (fun b : Idx => b.1.val * x) (fun b => b.1.val * y)
      (wordLength s * cost) (wordLength s * (10 * (s : ℝ)^3 * σ / a + 2 * ε + 2 * ε) + 2 * ε) := by
  intro ε cost
  have hW := hV.trans vle
  have stable {z : G s ℤ} (hz : Tiny W z) :
      Match Box.val (fun i : Box s L => i.val * z) ε := by
    apply Match.symm
    apply Box.match_right sc
    refine bound_dil_sub fun r => (hz r.i r.j).trans (Real.exp_le_exp.mpr (margin.trans ?_))
    have hr : (1 : ℝ) ≤ r.step := by exact_mod_cast r.step_pos
    exact add_le_add_right (le_mul_of_one_le_left hL hr) _
  have letter : ∀ u ∈ alphabet s ℓ W,
      Match (fun b : Idx => b.1.val) (fun b => b.1.val * u) ε ∧
      IdTrip P ℓ (fun b : Idx => b.1.val) (fun b => b.1.val * u)
        cost (10 * (s : ℝ)^3 * σ / a + 2 * ε) := by
    rintro _ ⟨i, t, ht, hd, rfl⟩
    refine ⟨match_batch (fun _ => stable (Tiny.simple i hW ht)), ?_⟩
    have offsets : Match (fun b : Idx => b.1.val)
        (fun b => b.1.val * simple i (b.2.1.val : ℤ)) ε := by
      refine match_batch fun j => ?_
      change Match Box.val (fun g : Box s L => g.val * simple i (j.1.val : ℤ)) ε
      apply stable
      apply Tiny.simple i hW
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact le_trans (Nat.cast_le.mpr j.1.isLt.le) width
    refine IdTrip.rematch (· * simple i t) offsets (IdTrip.batch fun g => ?_)
    simp only [Function.comp_apply, mul_assoc, ← simple_add, add_comm _ t]
    refine (hermite_idTrip fit P hP i g.val t ℓ hl hm hd).mono ?_ (by rw [mul_assoc])
    unfold cost
    gcongr
  have small : Tiny W (x⁻¹ * y) := ((hx.inv hV).mul hy).mono inv
  have move := word letter (small.word (by rw [map_mul, map_inv, eq, inv_mul_cancel]))
  have init : Match (fun b : Idx => b.1.val) (fun b => b.1.val * x) ε :=
    match_batch fun _ => stable (hx.mono vle)
  have result := IdTrip.rematch (· * (x⁻¹ * y)) init.symm move
  simpa only [Function.comp_def, mul_assoc, mul_inv_cancel_left] using result

#print axioms variableRepair

/-- The matching permutation precedes the repair. The output has the new
    mask on the right of a factor independent of the node. -/
theorem foldedInsertion {p : Params} {P : PacketSys (G p.s ℤ)}
    {I J : Type} [Fintype I] [Fintype J] {h e err : ℝ} (he : 0 ≤ e)
    (pad : J → G p.s ℤ)
    (repair : ∀ (l : p.primes) {x y : G p.s ℤ}, Tiny V x → Tiny V y →
      reduceHom p.s l x = reduceHom p.s l y →
      IdTrip P l (fun j => pad j * x) (fun j => pad j * y) h e)
    (g : I → G p.s ℤ) (u : p.Label → G p.s ℤ)
    (matchFar : Match g (fun i => g i * u none) err)
    (congr : ∀ l : p.primes, reduceHom p.s l (u (some l)) = reduceHom p.s l (u none))
    (small : ∀ (i : I) (l : p.primes), Tiny V (reduce l (g i * u none)) ∧
       Tiny V (reduce l (g i) * u (some l))) :
    FamilyTrip P (fun l : p.primes => l.val)
      (fun a (ij : I × J) => pad ij.2 * rep (g ij.1) a)
      (fun a (ij : I × J) => pad ij.2 * (rep (g ij.1) a * u a))
      (labelCost 0 h) (err + e) := by
  classical
  have perm : FamilyTrip P (fun l : p.primes => l.val)
      (fun a (ij : I × J) => pad ij.2 * rep (g ij.1) a)
      (fun a (ij : I × J) => pad ij.2 * rep (g ij.1 * u none) a) 0 err :=
    FamilyTrip.batch_right fun j =>
      FamilyTrip.of_match P matchFar (fun a x => pad j * rep x a)
  rw [← zero_add (labelCost 0 h : p.Label → ℝ)]
  refine perm.trans (FamilyTrip.batch fun i => ?_)
  choose R good rid using fun l => repair l (small i l).1 (small i l).2 (by
    rw [reduceHom_reduce, map_mul, map_mul, reduceHom_reduce, congr])
  refine ⟨fun a => a.elim 1 R, ?_, fun l => (rid l).trans (red_one l.val).symm⟩
  rintro (_ | l)
  · apply Good.one
    simp [rep]
    positivity
  · exact good l

#print axioms foldedInsertion
end OAI.NumberTheory.ABC.Effective.Fold
