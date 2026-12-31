import DyadicComparison
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Primitive evaluations of a grid word and its cyclic difference.

The projection is a list of factors 1 + S_p. Here S_p sums the p
translates by multiples of d/p. Every factor preserves both primitive
evaluations, since S_p produces a word with a nonzero period. Neither
squarefreeness of d nor primality of p is needed for this step.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.GridEvaluation

variable {K : Type*} [Field K] {d : ℕ} [NeZero d] {z : K}

/-- Evaluation at z of the polynomial with coefficients W. -/
def ev (z : K) (W : ZMod d → K) : K := ∑ i, W i * z^i.val

theorem ev_add (z : K) (U V : ZMod d → K) : ev z (U+V) = ev z U + ev z V := by
  simp only [ev,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem shift (hz : IsPrimitiveRoot z d) (W : ZMod d → K) (u : ZMod d) :
    ev z (fun i => W (i-u)) = ev z W * z^u.val := by
  unfold ev
  rw [Finset.sum_mul]
  symm
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro i
  change W i * z^i.val * z^u.val = W (i+u-u) * z^(i+u).val
  have h : z^((i.val+u.val) % d) = z^(i.val+u.val) := by
    simpa only [← hz.eq_orderOf] using pow_mod_orderOf z (i.val+u.val)
  rw [add_sub_cancel_right,ZMod.val_add,h,pow_add,mul_assoc]

theorem periodic (hz : IsPrimitiveRoot z d) (W : ZMod d → K) (u : ZMod d)
    (hu : u ≠ 0) (hw : ∀ i, W (i+u) = W i) : ev z W = 0 := by
  have h := shift hz W u
  have he : (fun i => W (i-u)) = W := by
    funext i
    simpa only [sub_add_cancel] using (hw (i-u)).symm
  rw [he] at h
  by_contra bad
  have hd := (hz.pow_eq_one_iff_dvd u.val).mp ((mul_eq_left₀ bad).mp h.symm)
  exact hu (by simpa using (ZMod.natCast_eq_zero_iff u.val d).mpr hd)

def orbitSum (p : ℕ) (W : ZMod d → K) (i : ZMod d) : K :=
  ∑ k ∈ Finset.range p, W (i + (k : ZMod d) * ↑(d/p))

omit [NeZero d] in
theorem orbit_period {p : ℕ} (hp : p ∣ d) (W : ZMod d → K) (i : ZMod d) :
    orbitSum p W (i + ↑(d/p)) = orbitSum p W i := by
  let u : ZMod d := ↑(d/p)
  have h : (p : ZMod d)*u = 0 := by
    unfold u
    rw [← Nat.cast_mul,Nat.mul_div_cancel' hp,ZMod.natCast_self]
  let f := fun k : ℕ => W (i + k*u)
  have ends : f p = f 0 := by simp [f,h]
  have eq := (Finset.sum_range_succ' f p).symm.trans (Finset.sum_range_succ f p)
  rw [ends] at eq
  refine Eq.trans ?_ (add_right_cancel eq)
  apply Finset.sum_congr rfl
  intro k _
  change W (i + u + k*u) = W (i + ↑(k+1)*u)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((k:ZMod d)*u),add_assoc]

theorem orbit_zero (hz : IsPrimitiveRoot z d) {p : ℕ} (hp : p ∣ d) (h₁ : 1 < p)
    (W : ZMod d → K) : ev z (orbitSum p W) = 0 := by
  apply periodic hz _ _ _ (orbit_period hp W)
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hp)
    (by omega)) (Nat.div_lt_self (NeZero.pos d) h₁)

/-- Applying the factors in the listed order from right to left. -/
def project : List ℕ → (ZMod d → K) → (ZMod d → K)
  | [], W => W
  | p :: ps, W => let U := project ps W; U + orbitSum p U

theorem ev_project (hz : IsPrimitiveRoot z d) (ps : List ℕ)
    (valid : ∀ p ∈ ps, p ∣ d ∧ 1 < p) (W : ZMod d → K) :
    ev z (project ps W) = ev z W := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,h₁⟩ := valid p (by simp)
    rw [project,ev_add,orbit_zero hz hp h₁,add_zero]
    exact ih (fun q hq => valid q (List.mem_cons_of_mem _ hq))

variable [CharP K 2]

/-- Vanishing at both roots forces any even support of size at most four
to be empty. This is the only use of the four-term obstruction. -/
theorem sparse_zero (hz : IsPrimitiveRoot z d) (s : Finset (ZMod d))
    (bound : s.card ≤ 4) (even : 2 ∣ s.card)
    (h : ∑ i ∈ s, z^i.val = 0) (hi : ∑ i ∈ s, (z⁻¹)^i.val = 0) :
    s = ∅ := by
  have inj : Function.Injective (fun i : ZMod d => z^i.val) := by
    intro a b he
    exact ZMod.val_injective d (hz.pow_inj a.val_lt b.val_lt he)
  have nz : ∀ i : ZMod d, z^i.val ≠ 0 := fun i =>
    pow_ne_zero _ (hz.ne_zero (NeZero.ne d))
  have cases : s.card = 0 ∨ s.card = 2 ∨ s.card = 4 := by omega
  rcases cases with h₀ | h₂ | h₄
  · exact Finset.card_eq_zero.mp h₀
  · obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp h₂
    simp only [Finset.sum_pair ab,CharTwo.add_eq_zero] at h
    exact (ab (inj h)).elim
  · obtain ⟨a,b,c,e,ab,ac,ae,bc,be,ce,rfl⟩ := Finset.card_eq_four.mp h₄
    simp [ab,ac,ae,bc,be,ce,inv_pow,← add_assoc] at h hi
    exact (DyadicComparison.inverse_sum_ne_zero (nz a) (nz b) (nz c) (nz e)
      (inj.ne ab) (inj.ne bc) (inj.ne ac.symm) h hi).elim

def Binary (W : ZMod d → K) : Prop := ∀ i, W i = 0 ∨ W i = 1

/-- Locations of adjacent changes, counting the wraparound edge. -/
noncomputable def jumps (W : ZMod d → K) : Finset (ZMod d) := by
  classical
  exact Finset.univ.filter (fun i => W i ≠ W (i-1))

theorem sum_jumps {W : ZMod d → K} (bin : Binary W) (f : ZMod d → K) :
    ∑ i ∈ jumps W, f i = ∑ i, (W i + W (i-1)) * f i := by
  classical
  unfold jumps
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases bin i with h | h <;> rcases bin (i-1) with g | g <;>
    simp [h,g,CharTwo.add_self_eq_zero]

theorem jumps_even {W : ZMod d → K} (bin : Binary W) : 2 ∣ (jumps W).card := by
  have he : ∑ i : ZMod d, W (i-1) = ∑ i, W i :=
    (Equiv.subRight (1:ZMod d)).sum_comp W
  have h := sum_jumps bin (fun _ => (1:K))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_add_distrib,
    he,CharTwo.add_self_eq_zero] at h
  exact (CharP.cast_eq_zero_iff K 2 _).mp h

theorem jumps_eval (hz : IsPrimitiveRoot z d) {W : ZMod d → K} (bin : Binary W)
    (h : ev z W = 0) : ∑ i ∈ jumps W, z^i.val = 0 := by
  rw [sum_jumps bin]
  change ev z (W + fun i => W (i-1)) = 0
  rw [ev_add,shift hz,h,zero_mul,zero_add]

/-- Both evaluations can vanish only on a constant binary word with
at most four adjacent changes. -/
theorem constant_of_pair (hz : IsPrimitiveRoot z d) {W : ZMod d → K}
    (bin : Binary W) (bound : (jumps W).card ≤ 4)
    (h : ev z W = 0) (hi : ev z⁻¹ W = 0) : ∀ i, W i = W 0 := by
  have empty := sparse_zero hz (jumps W) bound (jumps_even bin)
    (jumps_eval hz bin h) (jumps_eval hz.inv bin hi)
  have step : ∀ i, W (i+1) = W i := by
    intro i
    by_contra hne
    have hm : i+1 ∈ jumps W := by simp [jumps,hne]
    simp [empty] at hm
  have aux : ∀ n : ℕ, W n = W 0 := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ,step,ih]
  intro i
  simpa using aux i.val

/-- Applying any combination of these grid factors cannot turn a
nonconstant binary word with at most four changes into the zero word. -/
theorem constant_of_project_zero (hz : IsPrimitiveRoot z d) {W : ZMod d → K}
    (bin : Binary W) (bound : (jumps W).card ≤ 4)
    (ps : List ℕ) (valid : ∀ p ∈ ps, p ∣ d ∧ 1 < p) (zero : project ps W = 0) :
    ∀ i, W i = W 0 := by
  apply constant_of_pair hz bin bound
  · rw [← ev_project hz ps valid,zero]
    simp [ev]
  · rw [← ev_project hz.inv ps valid,zero]
    simp [ev]

/-- In fact any nonzero period of the projected word suffices. -/
theorem constant_of_project_periodic (hz : IsPrimitiveRoot z d) {W : ZMod d → K}
    (bin : Binary W) (bound : (jumps W).card ≤ 4)
    (ps : List ℕ) (valid : ∀ p ∈ ps, p ∣ d ∧ 1 < p)
    {u : ZMod d} (hu : u ≠ 0) (per : ∀ i, project ps W (i+u) = project ps W i) :
    ∀ i, W i = W 0 := by
  apply constant_of_pair hz bin bound
  · rw [← ev_project hz ps valid]
    exact periodic hz _ _ hu per
  · rw [← ev_project hz.inv ps valid]
    exact periodic hz.inv _ _ hu per

/-- Any Boolean combination of two cyclic arcs, including the two
arcs obtained by unfolding a folded interval. The arc with starting
point a and length m consists of positions i with (i−a).val < m. -/
def TwoArcs (W : ZMod d → K) : Prop :=
  ∃ (a b : ZMod d) (m n : ℕ), ∀ i j : ZMod d,
    ((i-a).val < m ↔ (j-a).val < m) →
    ((i-b).val < n ↔ (j-b).val < n) → W i = W j

private theorem arc_step {i a : ZMod d} {m : ℕ} (ha : i ≠ a) (hm : i ≠ a+m) :
    (i-a).val < m ↔ (i-1-a).val < m := by
  have hp : 0 < (i-a).val := by
    by_contra! h
    have he := ZMod.val_injective d ((Nat.eq_zero_of_le_zero h).trans ZMod.val_zero.symm)
    exact ha (sub_eq_zero.mp he)
  have ne : (i-a).val ≠ m := by
    intro he
    have h : i-a = (m:ZMod d) := by rw [← he, ZMod.natCast_zmod_val]
    exact hm ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
  haveI : Fact (1 < d) := ⟨(show 1 ≤ (i-a).val from hp).trans_lt (i-a).val_lt⟩
  have h₁ : (1 : ZMod d).val ≤ (i-a).val := by rwa [ZMod.val_one]
  rw [sub_right_comm,ZMod.val_sub h₁,ZMod.val_one]
  omega

omit [Field K] [CharP K 2] in
theorem two_arcs_bound {W : ZMod d → K} (arcs : TwoArcs W) :
    (jumps W).card ≤ 4 := by
  classical
  obtain ⟨a,b,m,n,pattern⟩ := arcs
  have hs : jumps W ⊆ {a,a+m,b,b+n} := by
    intro i hi
    have he : W i ≠ W (i-1) := (Finset.mem_filter.mp hi).2
    by_contra h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    exact he (pattern i (i-1) (arc_step h.1 h.2.1) (arc_step h.2.2.1 h.2.2.2))
  have h₁ := Finset.card_insert_le a {a+m,b,b+n}
  have h₂ := Finset.card_insert_le (a+m) {b,b+n}
  have h₃ := Finset.card_insert_le b {b+n}
  have h₄ := Finset.card_singleton (b+n)
  exact (Finset.card_le_card hs).trans (by omega)

/-- A projected two-arc binary word is aperiodic unless the input is
constant. This also covers the zero projection on grids of size > 1. -/
theorem two_arcs_periodic (hz : IsPrimitiveRoot z d) {W : ZMod d → K}
    (bin : Binary W) (arcs : TwoArcs W)
    (ps : List ℕ) (valid : ∀ p ∈ ps, p ∣ d ∧ 1 < p)
    {u : ZMod d} (hu : u ≠ 0) (per : ∀ i, project ps W (i+u) = project ps W i) :
    ∀ i, W i = W 0 :=
  constant_of_project_periodic hz bin (two_arcs_bound arcs) ps valid hu per

#print axioms two_arcs_bound
#print axioms two_arcs_periodic
#print axioms shift
#print axioms periodic
#print axioms orbit_period
#print axioms ev_project
#print axioms sparse_zero
#print axioms jumps_even
#print axioms jumps_eval
#print axioms constant_of_pair
#print axioms constant_of_project_zero
#print axioms constant_of_project_periodic

end FirstPrimes.GridEvaluation
