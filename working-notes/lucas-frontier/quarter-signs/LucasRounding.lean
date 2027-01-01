import IntegralReplacement
import FieldBudget

/- A small representative of every integral residue class via a rational
   spanning family. This does not require an integral basis of the order. -/
noncomputable section
namespace Granville
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes

variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m : ℕ}

theorem roundSpan {ι : Type} [Fintype ι] (b : ι → K)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range b))
    (int : ∀ i, IsIntegral ℤ (b i)) {B : ℝ}
    (bound : ∀ v : InfinitePlace K, ∀ i, v (b i) ≤ B)
    (x : K) : ∃ y : 𝓞 K, ∀ v : InfinitePlace K, v (x-y) ≤ Fintype.card ι * B := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    (span (show x ∈ (⊤ : Submodule ℚ K) from trivial))
  let y := ∑ i, (⌊c i⌋:K) * b i
  have iy : IsIntegral ℤ y := IsIntegral.sum _ fun i _ =>
    (isIntegral_intCast (⌊c i⌋)).mul (int i)
  refine ⟨⟨y, iy⟩, fun v => ?_⟩
  change v (x-y) ≤ _
  have e : x - y = ∑ i, (((c i - ⌊c i⌋ : ℚ):K)) * b i := by
    rw [← hc]
    simp only [y, ← Finset.sum_sub_distrib, Algebra.smul_def, eq_ratCast, Rat.cast_sub,
      Rat.cast_intCast, sub_mul]
  rw [e]
  refine (v.val.sum_le _ _).trans (le_trans (Finset.sum_le_sum
    (g := fun _ => B) (fun i _ => ?_)) (by simp))
  have h : ‖c i - ⌊c i⌋‖ ≤ 1 := by
    rw [← Rat.norm_cast_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr (Int.floor_le (c i)))]
    exact_mod_cast (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one (c i)).le)
  change v _ ≤ _
  rw [map_mul, InfinitePlace.map_ratCast]
  exact (mul_le_of_le_one_left (v.val.nonneg _) h).trans (bound v i)

namespace FieldData
variable (a : FieldData P Q m K)
theorem roundLucas (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    (x : K) : ∃ y : 𝓞 K, ∀ v : InfinitePlace K, v (x-y) ≤ (Module.finrank ℚ K:ℝ)*exp (ht a.g) := by
  have iz : IsIntegral ℤ a.z := IsIntegral.of_pow hm (by rw [a.zpow]; exact isIntegral_one)
  have int (i) : IsIntegral ℤ (products (a.a:K) a.z m i) := by
    unfold products
    split
    · exact a.a.property.mul (iz.pow _)
    · exact iz.pow _
  suffices ∀ v : InfinitePlace K, ∀ i, v (products (a.a:K) a.z m i) ≤ exp (ht a.g) by
    obtain ⟨ι,f,inj,e,li⟩ := exists_linearIndependent' ℚ (products (a.a:K) a.z m)
    let iF : Fintype ι := Fintype.ofInjective f inj
    obtain ⟨y,yb⟩ := roundSpan _ (e.symm ▸ span :
      ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m ∘ f)))
      (fun j => int (f j)) (fun v j => this v (f j)) x
    exact ⟨y,fun v => (yb v).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr li.fintype_card_le_finrank) (exp_pos _).le)⟩
  intro v i
  have hz : v a.z = 1 := by
    have h := congrArg v a.zpow
    rw [map_pow, map_one] at h
    exact (pow_left_inj₀ (apply_nonneg v _) zero_le_one hm.ne').mp (h.trans (one_pow _).symm)
  unfold products
  split
  · rw [map_mul, map_pow, hz, one_pow, mul_one]
    exact (le_max_left _ _).trans_eq (a.M_eq hp v)
  · rw [map_pow, hz, one_pow]
    exact one_le_exp (by linarith only [a.hsmall])

theorem residues (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    {N : ℕ} (hn : 0 < N) (t : 𝓞 K) : ∃ u : 𝓞 K, (N:𝓞 K) ∣ t-u ∧
      ∀ v : InfinitePlace K, v (u:K) ≤ N * ((Module.finrank ℚ K:ℝ)*exp (ht a.g)) := by
  obtain ⟨y,hy⟩ := a.roundLucas hp hm span ((t:K)/N)
  refine ⟨t-N*y, ⟨y,by ring⟩, fun v => ?_⟩
  push_cast
  have eq : (t:K)-N*(y:K) = N *((t:K)/N-y) := by
    rw [mul_sub, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (N:K) ≠ 0)]
  rw [eq,map_mul,InfinitePlace.map_natCast]
  exact mul_le_mul_of_nonneg_left (hy v) (Nat.cast_nonneg N)
/-- An integral version of the twisted triple with a Bézout certificate. -/
lemma integral_twist (hp : Admissible P Q) (hm : 0 < m) (k : ℕ) :
    ∃ b : Fin 3 → 𝓞 K, (∀ i, (b i:K) = a.twisted k i) ∧
      b 0 + b 1 = b 2 ∧ IsCoprime (b 0) (b 1) := by
  let z : 𝓞 K := ⟨a.z, IsIntegral.of_pow hm (by rw [a.zpow]; exact isIntegral_one)⟩
  have hz : z^m = 1 := by
    apply Subtype.ext
    change ((↑(z^m)):K) = ((1:𝓞 K):K)
    push_cast
    exact a.zpow
  have cop : IsCoprime a.a a.b := by
    have hs : (P:𝓞 K) = a.a + a.b := by
      apply Subtype.ext
      change (((P:𝓞 K)):K) = ((↑(a.a + a.b)):K)
      push_cast
      exact a.sum
    have hpq : (Q:𝓞 K) = a.a*a.b := by
      apply Subtype.ext
      change (((Q:𝓞 K)):K) = ((↑(a.a * a.b)):K)
      push_cast
      exact a.prod
    have l : IsCoprime (P:𝓞 K) (Q:𝓞 K) := hp.2.2.1.map (Int.castRingHom (𝓞 K))
    rw [hs,hpq] at l
    obtain ⟨r,s,h⟩ := l
    exact ⟨r+s*a.b, r,by linear_combination h⟩
  have copz : IsCoprime (a.a^k) z := by
    refine ⟨0,z^(m-1), ?_⟩
    rw [zero_mul, zero_add, ← pow_succ, Nat.sub_add_cancel hm, hz]
  refine ⟨![a.a^k,-(z*a.b^k),a.a^k + -(z*a.b^k)], ?_, rfl,
    (copz.mul_right cop.pow).neg_right⟩
  intro i
  fin_cases i <;> simp [twisted,sub_eq_add_neg] <;>
    exact Or.inl rfl

#print axioms integral_twist
#print axioms residues

def allowance (p : Setup) (U : ℝ) : ℝ :=
  U + (p.s:ℝ) * (100 * log p.H) + (log (Module.finrank ℚ K) + ht a.g)

/-- Every target with precisely scaled values has simultaneous cheap
    replacements, including at primes dividing the clearing factor. -/
theorem replacements (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    (p : Setup) (c : p.par.Code) (k : ℕ) (z : p.par.Axis → 𝓞 K)
    {D : ℕ} (hd : 0 < D) {U : ℝ} (small : (D:ℝ) ≤ exp U)
    (entry : ∀ i, (value z ((digitForm c).a i):K) = D * a.twisted k i) :
    ∀ l : p.primes, ∃ y : p.par.Axis → 𝓞 K,
      value y ((digitForm c).a 0) + value y ((digitForm c).a 1) =
        value y ((digitForm c).a 2) ∧
      (∀ i, value y ((digitForm c).a i) ≠ 0) ∧
      (∀ j, (l.val:𝓞 K)^p.s ∣ z j - y j) ∧
      ∀ (v : InfinitePlace K) j, v (y j:K) ≤ exp ((p.k:ℝ)^3 * (a.allowance p U+3)) := by
  obtain ⟨b,coe,add,cop⟩ := a.integral_twist hp hm k
  have eq (i) : value z ((digitForm c).a i) = D*b i := by
    apply Subtype.ext
    change (value z ((digitForm c).a i):K) = (↑((D:𝓞 K)*b i):K)
    push_cast
    rw [entry,← coe]
  have d1 : (1:ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr Module.finrank_pos
  have h0 : 0 ≤ ht a.g := by linarith only [a.hsmall]
  have u0 : 0 ≤ U := Real.one_le_exp_iff.mp ((Nat.one_le_cast.mpr hd).trans small)
  have hL : 0 ≤ a.allowance p U := add_nonneg
    (add_nonneg u0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (log_nonneg p.one_le_H)))) (add_nonneg (log_nonneg d1) h0)
  intro l
  let M := l.val^p.s
  have m1 : 1 < M := one_lt_pow₀ (p.prime l).one_lt (NeZero.ne p.s)
  have mB : (M:ℝ) ≤ exp ((p.s:ℝ) * (100 * log p.H)) := by
    rw [exp_nat_mul, show (100:ℝ) * log p.H = log (p.H^100) by rw [log_pow]; norm_num,
      exp_log (pow_pos p.H_pos _)]
    unfold M
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (p.prime_hi l) _
  have nB : (D:ℝ)*M * ((Module.finrank ℚ K:ℝ) * exp (ht a.g)) ≤ exp (a.allowance p U) := by
    unfold allowance
    rw [exp_add,exp_add,exp_add,exp_log (by linarith only [d1] : 0 < (Module.finrank ℚ K:ℝ))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul small mB (Nat.cast_nonneg _) (exp_pos _).le)
      (by positivity)
  have nq : (D:ℝ)*M ≤ exp (a.allowance p U) := (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le d1 (one_le_exp h0))).trans nB
  have res (t : 𝓞 K) : ∃ u : 𝓞 K, (D:𝓞 K)*M ∣ t-u ∧
      ∀ v : InfinitePlace K, v (u:K) ≤ exp (a.allowance p U) := by
    obtain ⟨u,eu,bu⟩ := a.residues hp hm span (Nat.mul_pos hd (zero_lt_one.trans m1)) t
    rw [Nat.cast_mul] at eu
    refine ⟨u,eu, fun v => ?_⟩
    exact (bu v).trans (by rw [Nat.cast_mul]; exact nB)
  obtain ⟨y,yr,yn,yc,yb⟩ := integralReplacement c z b hd m1 add cop eq hL nq res
  exact ⟨y,yr,yn,by simpa only [M, Nat.cast_pow] using yc, yb⟩
#print axioms replacements

end FieldData
end Granville
