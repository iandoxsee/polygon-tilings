import GapExact

/-! An integral truncated square root without power series. The signed
rescaling q = 4m has the same absolute values as 4|m| at every place. -/
noncomputable section
open NumberField Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

def iterateRoot (L : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 0
  | n+1 => L-X*(iterateRoot L n)^2

theorem iterate_error (L : ℤ[X]) (s : ℕ) :
    ∃ J : ℤ[X], iterateRoot L s + X*(iterateRoot L s)^2 - L = X^s*J := by
  induction s with
  | zero => exact ⟨-L, by simp [iterateRoot]⟩
  | succ n ih =>
    obtain ⟨J,hJ⟩ := ih
    refine ⟨-J * (L-X*(iterateRoot L n)^2 + iterateRoot L n), ?_⟩
    rw [iterateRoot,pow_succ]
    linear_combination -X*(L-X*(iterateRoot L n)^2 + iterateRoot L n)*hJ

def rescale (P : ℤ[X]) (m : ℤ) : ℤ[X] := P.comp (C (4*m)*X)

def radical (F : ℤ[X]) (m : ℤ) (s : ℕ) :=
  1 + 2*X*iterateRoot (rescale F.divX m) s

theorem radical_error {F : ℤ[X]} {m : ℤ} (hm : F.coeff 0 = m) (s : ℕ) :
    ∃ J : ℤ[X], C m * (radical F m s)^2 - rescale F m = 4*C m*X^s*J := by
  have hF : rescale F m = C (4*m)*X*rescale F.divX m + C m := by
    unfold rescale
    conv_lhs => rw [← F.X_mul_divX_add]
    rw [add_comp,mul_comp,X_comp,C_comp,hm]
  obtain ⟨J,hJ⟩ := iterate_error (rescale F.divX m) s
  refine ⟨X*J,?_⟩
  rw [hF,map_mul,map_ofNat]
  unfold radical
  linear_combination 4*C m*X*hJ

/-- After rescaling, the two approximation polynomials are integral,
and their difference against the radical is divisible by X^s. -/
structure Approx (F A B : ℤ[X]) (m : ℤ) (r s : ℕ) where
  U : ℤ[X]
  V : ℤ[X]
  D : ℤ[X]
  degU : U.natDegree ≤ r
  degV : V.natDegree ≤ r
  left : rescale A m = C (4*m)^r * U
  right : rescale B m = C (4*m)^r * V
  error : U - radical F m s * V = X^s * D

variable {K : Type*} [Field K]
abbrev ev (z : K) (P : ℤ[X]) : K := P.eval₂ (Int.castRingHom K) z

theorem ev_rescale (t : K) (P : ℤ[X]) (m : ℤ) :
    ev t (rescale P m) = ev (4*(m:K)*t) P := by
  simp only [ev,rescale,eval₂_comp,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom,
    Int.cast_mul,Int.cast_ofNat]

theorem ev_radical {F : ℤ[X]} {m : ℤ} (hm : F.coeff 0 = m) (s : ℕ)
    {c y t : K} (hc : c^2 = (m:K)) (hy : y^2 = ev (4*(m:K)*t) F) :
    ∃ J : ℤ[X], (c*ev t (radical F m s))^2 - y^2 = (2*c)^2*t^s*ev t J := by
  obtain ⟨J,hJ⟩ := radical_error hm s
  refine ⟨J, ?_⟩
  rw [hy,← ev_rescale,mul_pow,hc,mul_pow,hc]
  have he := congrArg (ev t) hJ
  simp only [ev,eval₂_sub,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_ofNat,Int.coe_castRingHom] at he
  norm_num
  exact he

variable {F A B : ℤ[X]} {m : ℤ} {r s : ℕ}

theorem ev_approx (p : Approx F A B m r s) (t : K) :
    ev (4*(m:K)*t) A = (4*(m:K))^r*ev t p.U ∧
    ev (4*(m:K)*t) B = (4*(m:K))^r*ev t p.V ∧
    ev t p.U - ev t (radical F m s)*ev t p.V = t^s*ev t p.D := by
  rw [← ev_rescale, ← ev_rescale, p.left, p.right]
  have he := congrArg (ev t) p.error
  simp only [ev,eval₂_sub,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,Int.coe_castRingHom,
    Int.cast_mul,Int.cast_ofNat] at he ⊢
  exact ⟨trivial, trivial, he⟩

end FirstPrimes.HeightGap
end
