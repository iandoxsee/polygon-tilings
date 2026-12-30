import FourConjugates

namespace FirstPrimes.FourConjugates
variable {K L : Type*} [Field K] [Field L] {a b d f u t z : K}

/-- Pairwise distinct branch points and nonzero twist imply three
distinct cubic roots. Characteristic different from two is needed to
interpret the equation as a smooth elliptic curve. -/
theorem separate_roots (hu : u ≠ 0) (hab : a ≠ b) (had : a ≠ d) (haf : a ≠ f)
    (hbd : b ≠ d) (hbf : b ≠ f) (hdf : d ≠ f) :
    root₁ u a b d f ≠ 0 ∧ root₂ u a b d f ≠ 0 ∧
    root₁ u a b d f ≠ root₂ u a b d f ∧ scale u b d f ≠ 0 := by
  have nz : ∀ i j k l : K, i ≠ j → k ≠ l → u*(i-j)*(k-l) ≠ 0 :=
    fun _ _ _ _ h h' => mul_ne_zero (mul_ne_zero hu (sub_ne_zero.mpr h)) (sub_ne_zero.mpr h')
  refine ⟨nz _ _ _ _ hab hdf.symm, nz _ _ _ _ had hbf.symm, ?_, nz _ _ _ _ hbf.symm hdf.symm⟩
  apply sub_ne_zero.mp
  rw [show root₁ u a b d f - root₂ u a b d f = u*(a-f)*(b-d) by unfold root₁ root₂; ring]
  exact nz _ _ _ _ haf hbd

theorem ordinate_iff (ht : t ≠ f) (hfa : f ≠ a) (hm : scale u b d f ≠ 0) :
    Y u a b d f t z ^ 2 = cubic u a b d f (X u a b d f t) ↔
      z^2 = u*(t-a)*(t-b)*(t-d)*(t-f) := by
  have hc := pow_ne_zero 2 (div_ne_zero (mul_ne_zero hm (sub_ne_zero.mpr hfa))
    (pow_ne_zero 2 (sub_ne_zero.mpr ht)))
  rw [← sub_eq_zero, ordinate_identity ht, mul_eq_zero, or_iff_right hc, sub_eq_zero]

/-- The two possible orientations use the same parameter identity. -/
theorem signed_factor (P Q s x : K) (hs : s^2 = 1) (hq : Q ≠ 0) :
    (s*Q)*(s*(P^2/Q-2)-x) = P^2-2*Q-s*Q*x := by
  field_simp
  linear_combination (P^2-2*Q)*hs

def parameter (P Q s : ℤ) : K := (s:K)*((P:K)^2/(Q:K)-2)

theorem branch_map {P Q s δ : ℤ} {η A : K} {e : ℕ}
    (h : Branch ((s:K)*Q) (parameter P Q s) δ η A e) (σ : K →+* K) :
    Branch ((s:K)*Q) (parameter P Q s) δ (σ η) (σ A) e := by
  obtain ⟨w,hw⟩ := h
  refine ⟨σ w, ?_⟩
  simpa only [parameter, map_mul, map_pow, map_sub, map_ofNat, map_intCast, map_div₀]
    using congrArg σ hw

/-- A single factorization with arbitrary twist A, transported by four
field maps, suffices. The exponent of the ramified factor is unrestricted. -/
theorem conjugate_cover {P Q s δ : ℤ} {η A : K} {e N : ℕ}
    {ι : K →+* L} {ζ : L} (hz : ζ ≠ 0) (hN : N % 2 = 1) (ho : ζ^N = 1)
    (hη : ι η = ζ + ζ⁻¹)
    (hq : (s:K)*Q ≠ 0) (hs : (s:K)^2 = 1)
    (h : ∃ w : K, (P:K)^2-2*Q-(s:K)*Q*η = (δ:K)*A*(2-η)^e*w^2)
    (i j k l : K →+* K) (ha : IsTrace ι ζ (i η)) (hb : IsTrace ι ζ (j η))
    (hd : IsTrace ι ζ (k η)) (hf : IsTrace ι ζ (l η))
    (ht : parameter P Q s ≠ l η) :
    let T : K := parameter P Q s
    let U := i A*j A*k A*l A
    ∃ Z, Z^2 = U*(T-i η)*(T-j η)*(T-k η)*(T-l η) ∧
       Y U (i η) (j η) (k η) (l η) T Z ^ 2 =
         cubic U (i η) (j η) (k η) (l η) (X U (i η) (j η) (k η) (l η) T) := by
  have hQ : (Q:K) ≠ 0 := right_ne_zero_of_mul hq
  have base : Branch ((s:K)*Q) (parameter P Q s) δ η A e := by
    unfold Branch parameter
    rw [signed_factor _ _ _ _ hs hQ]
    exact h
  exact four_to_cubic hq ht (branch_map base i) (branch_map base j)
    (branch_map base k) (branch_map base l)
    (trace_classes hz hN ho hη ha).1 (trace_classes hz hN ho hη hb).1
    (trace_classes hz hN ho hη hd).1 (trace_classes hz hN ho hη hf).1

/-- For the twists 1+cη with c = ±1 the center is -c. -/
theorem linear_center {c : K} (hc : c^2 = 1) :
    let U := (1+c*a)*(1+c*b)*(1+c*d)*(1+c*f)
    U^2 = U*(-c-a)*(-c-b)*(-c-d)*(-c-f) := by
  have he (x : K) : -c-x = -c*(1+c*x) := by linear_combination x * hc
  have h4 : (-c)^4 = 1 := by rw [show 4 = 2*2 by rfl, pow_mul, neg_sq, hc, one_pow]
  intro U
  rw [he a, he b, he d, he f]
  calc
    _ = (-c)^4 * U^2 := by rw [h4, one_mul]
    _ = _ := by unfold U; ring

end FirstPrimes.FourConjugates
