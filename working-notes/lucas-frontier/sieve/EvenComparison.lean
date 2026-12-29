import FirstPrimes.MovingCut

/-! One cutoff for all conjugates and all lower levels at an odd conductor.
The reference and Lucas moduli are specified by their real products. -/
noncomputable section
namespace FirstPrimes.EvenComparison
open FirstPrimes.MovingCut FirstPrimes.TracePlaces FirstPrimes.LatticeBridge
open FirstPrimes.TraceUnits FirstPrimes.SineUnit Finset
variable {m i j : ℕ} {P Q : ℤ}

private theorem decreasing (hm : 3 < m) (hj : j ∈ places m) (h : i ≤ j) :
    trace m j ≤ trace m i := by
  have hj' := (mem_filter.mp hj).2.2
  have h1 : 2*(j:ℝ) < m := by exact_mod_cast hj'
  have h2 : (i:ℝ) ≤ j := by exact_mod_cast h
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold trace ang
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith [mul_lt_mul_of_pos_right h1 Real.pi_pos]
  · gcongr

private theorem segment (hm : 3 < m) (f : ℕ → Prop)
    (mono : ∀ {i j}, j ∈ places m → i ≤ j → f j → f i) :
    ∃ k : ℕ, 2*k < m ∧ ∀ j ∈ places m, f j ↔ j ≤ k := by
  classical
  let S := insert 0 ((places m).filter f)
  have ne : S.Nonempty := ⟨0,mem_insert_self ..⟩
  let k := S.max' ne
  have hk : k = 0 ∨ k ∈ places m ∧ f k := by
    simpa [S] using (max'_mem S ne : k ∈ S)
  refine ⟨k,?_,fun j hj => ⟨fun hj' => le_max' S j (mem_insert_of_mem (mem_filter.mpr
    ⟨hj,hj'⟩)),fun h => ?_⟩⟩
  · rcases hk with e|⟨a,_⟩
    · omega
    · exact (mem_filter.mp a).2.2
  · rcases hk with e|⟨a,b⟩
    · have h0 : j = 0 := by omega
      have c := (mem_filter.mp hj).2.1
      rw [h0,Nat.coprime_zero_right] at c
      omega
    · exact mono a h b

def slope (Q : ℤ) (twice : Bool) := if twice then Q else -Q
def mask (twice : Bool) (k j : ℕ) : ZMod 2 :=
  if twice then (if k < j then 1 else 0) else (if j ≤ k then 1 else 0)

theorem cutoff (hm : 3 < m) (b : ℤ) (hq : 0 < Q) (twice : Bool) :
    ∃ k : ℕ, 2*k < m ∧ ∀ j ∈ places m, cut m b (slope Q twice) j = mask twice k j := by
  have hQ : (0:ℝ) < Q := by exact_mod_cast hq
  cases twice
  · obtain ⟨k,hk,e⟩ := segment hm (fun j => (b:ℝ) + -(Q:ℝ)*trace m j < 0)
      (fun hj h f => by dsimp at f; linarith [mul_le_mul_of_nonneg_left (decreasing hm hj h) hQ.le])
    refine ⟨k,hk,fun j hj => ?_⟩
    have d := e j hj
    simp only [neg_mul,← sub_eq_add_neg,sub_neg] at d
    simp [cut,slope,tone,PhaseLaw.neg,mask,d]
  · obtain ⟨k,hk,e⟩ := segment hm (fun j => ¬ (b:ℝ) + Q*trace m j < 0)
      (fun hj h f => by dsimp at f; linarith [mul_le_mul_of_nonneg_left (decreasing hm hj h) hQ.le])
    refine ⟨k,hk,fun j hj => ?_⟩
    have d := not_congr (e j hj)
    rw [not_not,not_le] at d
    simp [cut,slope,tone,PhaseLaw.neg,mask,d]

private theorem reference (m : ℕ) (x u : ℤ) : corr m 5 (-2) x u false = 0 := by
  apply sum_eq_zero
  intro j _
  have h : ¬ (5:ℝ) < 2*trace m j := by
    unfold trace
    linarith [Real.cos_le_one (2*ang m j)]
  simp [cut,tone,PhaseLaw.neg,h]

private theorem strip {a : ℤ} {l z : ℕ} (h : Odd (l*z^2))
    (c : IsCoprime a ((l*z^2:ℕ):ℤ)) : jacobiSym a (l*z^2) = jacobiSym a l := by
  have hl : NeZero l := ⟨left_ne_zero_of_mul h.pos.ne'⟩
  have hz : NeZero (z^2) := ⟨right_ne_zero_of_mul h.pos.ne'⟩
  rw [Nat.cast_mul,Nat.cast_pow,sq] at c
  have d : a.gcd z = 1 := by
    simpa only [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast] using
      c.of_mul_right_right.of_mul_right_right
  rw [jacobiSym.mul_right,jacobiSym.pow_right,jacobiSym.sq_one d,mul_one]

private theorem data (c : IsCoprime P Q) (e : Q ≡ 2 [ZMOD 4]) (twice : Bool) :
    IsCoprime (P^2-2*Q) (slope Q twice) ∧
    P^2-2*Q ≡ 5 [ZMOD 4] ∧ slope Q twice ≡ -2 [ZMOD 4] := by
  have co : IsCoprime (P^2-2*Q) Q := by
    obtain ⟨a,b,d⟩ := (show IsCoprime (P^2) Q from c.pow_left)
    exact ⟨a,b+2*a,by linear_combination d⟩
  have o : P%2 = 1 := by
    by_contra h
    unfold Int.ModEq at e
    obtain ⟨a,ha⟩ : 2 ∣ P := by omega
    obtain ⟨b,hb⟩ : 2 ∣ Q := by omega
    obtain ⟨x,y,g⟩ := c
    have : (2:ℤ) ∣ 1 := ⟨x*a+y*b,by rw [← g,ha,hb];ring⟩
    omega
  refine ⟨by cases twice; exact co.neg_right; exact co,?_,?_⟩
  · have s : P ≡ 1 [ZMOD 4] ∨ P ≡ 3 [ZMOD 4] := by unfold Int.ModEq; omega
    rcases s with s|s <;> have h := s.pow 2 <;> unfold Int.ModEq at * <;> omega
  · unfold slope
    unfold Int.ModEq at *
    split <;> omega

/-- All tests share the same two evaluation points and the same interval.
The factor l need not be prime or coprime to z. -/
theorem simultaneous (hm : 3 < m) (o : Odd m) (c : IsCoprime P Q)
    (e : Q ≡ 2 [ZMOD 4]) (hq : 0 < Q) (twice : Bool) :
    ∃ (D R k : ℕ) (t r : ℤ),
    norm m (P^2-2*Q) (slope Q twice) = D ∧ norm m 5 (-2) = R ∧
    Odd D ∧ Odd R ∧ 2*k < m ∧
    P^2-2*Q+slope Q twice*t ≡ 0 [ZMOD (D:ℤ)] ∧
    5+(-2)*r ≡ 0 [ZMOD (R:ℤ)] ∧
    ∀ (l z : ℕ), D = l*z^2 → ∀ (x u : ℤ), ¬(m:ℤ) ∣ x → Odd u → u.natAbs.Coprime m →
    jacobiSym (eval t m false x u) l * jacobiSym (eval r m false x u) R =
      sign (∑ j ∈ places m, mask twice k j * unitBit m x u j) := by
  obtain ⟨cv,bc,vw⟩ := data c e twice
  have cw : IsCoprime (5:ℤ) (-2) := ⟨1,2,by decide⟩
  obtain ⟨D,d,od,_,t,et⟩ := arithmetic hm o cv
  obtain ⟨R,a,oa,_,r,er⟩ := arithmetic hm o cw
  obtain ⟨k,hk,g⟩ := cutoff hm (P^2-2*Q) hq twice
  refine ⟨D,R,k,t,r,d,a,od,oa,hk,et,er,?_⟩
  intro l z dz x u nx ou cu
  subst D
  have h := (MovingCut.compare hm o cv cw bc vw d a et er nx ou cu false).1
  have cop := (MovingCut.compare hm o cw cv bc.symm vw.symm a d er et nx ou cu false).2
  rw [strip od cop,reference,add_zero] at h
  rw [h]
  apply congrArg sign
  apply sum_congr rfl
  intro j hj
  rw [g j hj]
  rfl

/-- Pairing inverse primitive roots identifies the absolute real product
without assuming real roots or positivity of the individual factors. -/
theorem homogeneous (hm : 3 < m) (o : Odd m) (b v : ℤ) (a d : ℂ)
    (hb : (b:ℂ) = a^2+d^2) (hv : (v:ℂ) = -(a*d)) :
    norm m b v = ‖∏ z ∈ primitiveRoots m ℂ, (a-d*z)‖ := by
  classical
  have mp : 0 < m := by omega
  have inv (z : ℂ) (hz : z ∈ primitiveRoots m ℂ) : z⁻¹ ∈ primitiveRoots m ℂ :=
    (mem_primitiveRoots mp).mpr ((mem_primitiveRoots mp).mp hz).inv
  have flip : ∏ z ∈ primitiveRoots m ℂ, (a-d*z⁻¹) =
      ∏ z ∈ primitiveRoots m ℂ, (a-d*z) :=
    prod_bij' (fun z _ => z⁻¹) (fun z _ => z⁻¹) inv inv
      (fun z _ => inv_inv z) (fun z _ => inv_inv z) (fun _ _ => rfl)
  let y := ∏ j ∈ places m, ((b:ℝ)+v*trace m j)
  have h : (y:ℂ)^2 = (∏ z ∈ primitiveRoots m ℂ, (a-d*z))^2 := by
    have hy : (y:ℂ) = ∏ j ∈ places m, ((b:ℂ)+v*↑(trace m j)) := by simp [y]
    rw [hy,← TracePlaces.fold hm o (fun z => (b:ℂ)+v*z),sq (∏ z ∈ primitiveRoots m ℂ, (a-d*z))]
    conv_rhs => rhs; rw [← flip]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro z hz
    have nz := ((mem_primitiveRoots mp).mp hz).ne_zero mp.ne'
    rw [hb,hv]
    field_simp
    ring
  have e := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs] at e
  exact (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp e

theorem reference_norm (hm : 3 < m) (o : Odd m) :
    norm m 5 (-2) = ‖Polynomial.eval 2 (Polynomial.cyclotomic m ℂ)‖ := by
  rw [homogeneous hm o 5 (-2) 2 1 (by norm_num) (by norm_num),
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (prim hm)]
  simp [Polynomial.eval_prod]

/-- The comparison in root coordinates. For twice = true, replacing
β by -β uses the primitive 2m-th roots, since m is odd. -/
theorem lucas (hm : 3 < m) (o : Odd m) (c : IsCoprime P Q)
    (e : Q ≡ 2 [ZMOD 4]) (hq : 0 < Q) (twice : Bool)
    (α β : ℂ) (s : (P:ℂ) = α+β) (p : (Q:ℂ) = α*β) :
    ∃ (D R k : ℕ) (t r : ℤ),
    ‖∏ z ∈ primitiveRoots m ℂ, (α-(if twice then -β else β)*z)‖ = (D:ℝ) ∧
    ‖Polynomial.eval 2 (Polynomial.cyclotomic m ℂ)‖ = (R:ℝ) ∧
    Odd D ∧ Odd R ∧ 2*k < m ∧
    P^2-2*Q+slope Q twice*t ≡ 0 [ZMOD (D:ℤ)] ∧
    5+(-2)*r ≡ 0 [ZMOD (R:ℤ)] ∧
    ∀ (l z : ℕ), D = l*z^2 → ∀ (x u : ℤ), ¬(m:ℤ) ∣ x → Odd u → u.natAbs.Coprime m →
    jacobiSym (eval t m false x u) l * jacobiSym (eval r m false x u) R =
      sign (∑ j ∈ places m, mask twice k j * unitBit m x u j) := by
  have f := simultaneous hm o c e hq twice
  rw [reference_norm hm o,homogeneous hm o _ _ α (if twice then -β else β)] at f
  · exact f
  · push_cast
    rw [s,p]
    split <;> ring
  · cases twice <;> simp [slope,p]

#print axioms lucas
end FirstPrimes.EvenComparison
