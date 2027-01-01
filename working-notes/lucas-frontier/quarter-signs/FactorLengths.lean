import FactorInputs

noncomputable section
namespace Granville.FieldData
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open LucasTail.Probe

/-- Leave two units of length for rounding and the clearing factor. The same
    code controls the whole triple. The per-block loss is at most 3 E². -/
theorem factorCode (p : Setup) {Z : ℝ} (hz : 0 < Z)
    (room : p.H + 1 ≤ ((p.k:ℝ)-2)*Z)
    (B : Fin 3 → Fin p.par.E → ℝ) (pos : ∀ i x, 0 ≤ B i x)
    (bound : ∀ i x, B i x ≤ p.H+1)
    (total : ∀ i, ∑ x, (powIdx x:ℝ) * B i x ≤ p.H + 1) :
    ∃ c : p.par.Code, (digitForm c).K ≤ p.k + 3*p.par.E^2 ∧
      ∀ i x, B i x + 2*Z ≤ (len c i x:ℝ)*Z := by
  have small (i x) : (⌊B i x / Z⌋₊ : ℝ) ≤ p.k-2 := (Nat.floor_le
    (div_nonneg (pos i x) hz.le)).trans ((div_le_iff₀ hz).mpr ((bound i x).trans room))
  let c : p.par.Code := fun i x => ⟨⌊B i x / Z⌋₊ + 2, by
    have b : ⌊B i x / Z⌋₊ + 2 ≤ p.k := by
      exact_mod_cast ((le_sub_iff_add_le).mp (small i x) :
        (⌊B i x / Z⌋₊:ℝ)+2 ≤ (p.k:ℝ))
    exact Nat.lt_succ_of_le b⟩
  have e (i x) : (len c i x:ℝ) = ⌊B i x/Z⌋₊ + 3 := by
    simp only [len,c,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; ring
  refine ⟨c,?_, fun i x => ?_⟩
  · obtain ⟨i,eq⟩ := K_eq c
    have L (x) : (powIdx x:ℝ) * len c i x * Z ≤ (powIdx x:ℝ) * B i x + 3 * p.par.E * Z := by
      rw [e]
      have aux := (le_div_iff₀ hz).mp (Nat.floor_le (div_nonneg (pos i x) hz.le))
      have px : (powIdx x:ℝ) ≤ p.par.E := by exact_mod_cast powIdx_le x
      linarith only [mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (powIdx x)),
        mul_le_mul_of_nonneg_right px hz.le]
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => L x)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
    rw [eq,Form.k]
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    apply le_of_mul_le_mul_right _ hz
    change (∑ x, (powIdx x:ℝ)*len c i x)*Z ≤ _
    linarith only [sum,total i,room,hz]
  · rw [e]
    have h := (div_lt_iff₀ hz).mp (Nat.lt_floor_add_one (B i x/Z))
    linarith only [h]
#print axioms factorCode
variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m : ℕ}
variable (a : FieldData P Q m K)

/-- Factor bounds before the choice of code, base or coordinates. -/
structure WeightData (p : Setup) (k : ℕ) where
  D : ℕ
  hd : 0 < D
  U : ℝ
  small : (D:ℝ) ≤ exp U
  Z : ℝ
  hz : 1 ≤ Z
  room : p.H + 1 ≤ ((p.k:ℝ)-2)*Z
  clear : U ≤ Z
  B : Fin 3 → Fin p.par.E → ℝ
  pos : ∀ i x, 0 ≤ B i x
  bound : ∀ i x, B i x ≤ p.H+1
  total : ∀ i, ∑ x, (powIdx x:ℝ) * B i x ≤ p.H + 1
  f : Fin 3 → Fin p.par.E → 𝓞 K
  identity (j) : ((↑(∏ x, f j x ^ powIdx x)):K) = D * a.twisted k j
  fits (j x) (v : InfinitePlace K) : v (f j x:K) ≤ exp (B j x + U)
  h : p.Label → ℝ
  target : h none = p.height none
  floor (i) : p.height i ≤ h i
  gap (l : p.primes) : p.σ.separation * h (some l) ≤ h none
  W : p.Label → ℝ
  nonneg (i) : 0 ≤ W i
  capacity : 2*exp Z*(1+2*((Module.finrank ℚ K:ℝ)*exp (ht a.g))) ≤ exp (W none)
  base : Z ≤ W none
  cheap (l : p.primes) : (p.k:ℝ)^3 * (a.allowance p U + 3) ≤ W (some l)
  budget (i) : (p.T : ℝ) * (((p.k:ℝ)+3*(p.par.E:ℝ)^2 + 2 : ℝ) * (W i+3)) ≤ 3*h i
  tight : ((p.k:ℝ)+3*(p.par.E:ℝ)^2 + 2 : ℝ) * (W none+3) ≤ 1.001 * p.H
  x : Fin p.par.E
  top : 300 ≤ powIdx x
  high (v : InfinitePlace K) (j : Fin 3) :
    v (f j x:K) ≤ exp (B j x + U -
      (p.H + 1 - log (v (a.twisted k j))) / powIdx x)
  mass (v : FinPlace K) : ∃ (j : Fin 3) (w : Fin p.par.E → ℝ),
    (∀ y, 0 ≤ w y) ∧
    (∑ y, (powIdx y : ℝ) * w y) = -logs (a.twisted k) (.fin v) ∧
    (∑ y, w y) ≤ localRad (a.twisted k) (.fin v) + (∑ y, (powIdx y : ℝ) * w y) / 300 ∧
    ∀ y, v.abv (f j y:K) ≤ exp (-w y)


theorem of_weights (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    {k : ℕ} (hk : 0 < k) {p : Setup} (b : a.WeightData p k)
    (routes : RoutesAt K p b.h b.W) :
    ∃ c : p.par.Code, Nonempty (Inputs p c (a.twisted k) (localRad (a.twisted k))) := by
  have zp := zero_lt_one.trans_le b.hz
  obtain ⟨c,bk,lo⟩ := factorCode p zp b.room b.B b.pos b.bound b.total
  have degree : ((digitForm c).K:ℝ)+2 ≤ (p.k:ℝ)+3*(p.par.E:ℝ)^2+2 :=
    add_le_add (by exact_mod_cast bk) le_rfl
  let R := ⌈exp b.Z⌉₊
  have el : exp b.Z ≤ (R:ℝ) := Nat.le_ceil _
  have two : 2 ≤ exp b.Z := by linarith only [add_one_le_exp b.Z, b.hz]
  have low : 2 ≤ R := by exact_mod_cast (two.trans el)
  have upper : (R:ℝ) ≤ 2*exp b.Z := (Nat.ceil_lt_add_one (exp_pos b.Z).le).le.trans (by
    linarith only [two])
  have large (i x) : b.B i x + b.U ≤ (len c i x:ℝ)*b.Z :=
    by linarith only [lo i x,b.clear,zp]
  refine ⟨c, a.of_factors hp hm span hk (c := c) (p := p)
    ⟨b.D,b.hd,b.U,b.small,R,low,b.f,b.identity,?_,b.h,b.target,b.floor,b.gap,
      b.W,b.nonneg,?_,b.cheap,?_,?_,b.x,b.top,?_,b.mass⟩ routes⟩
  · intro j x v
    apply (b.fits j x v).trans
    apply (exp_le_exp.mpr (large j x)).trans
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le el _
  · exact (mul_le_mul_of_nonneg_right upper (by positivity)).trans b.capacity
  · intro i
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right degree
      (by linarith only [b.nonneg i] : 0 ≤ b.W i + 3)) (Nat.cast_nonneg p.T)).trans (b.budget i)
  · exact (mul_le_mul_of_nonneg_right degree
      (by linarith only [b.nonneg none] : 0 ≤ b.W none + 3)).trans b.tight
  · intro v j
    exact (b.high v j).trans (exp_le_exp.mpr (sub_le_sub_right ((large j b.x).trans
      (mul_le_mul_of_nonneg_left b.base (Nat.cast_nonneg _))) _))
#print axioms of_weights

end Granville.FieldData
