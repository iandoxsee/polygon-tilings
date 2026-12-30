import IntegralHalving
import SyncRank

/-! Iterate integral halving without a depth bound. -/
namespace FirstPrimes.BinarySync
variable {R B W : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsReduced B]
  [AddCommGroup W]

def SquareModFour (x : R) : Prop := ∃ u, (4:R) ∣ x-u^2
variable {ρ : R →+* B} {r t X : R} {L I J r₀ t₀ : B} {O : B × B →+ W}

omit [IsDomain R] [IsReduced B] in
/-- A square product of three coincident units modulo four makes each
one square modulo four. A lift of the inverse modulo two suffices. -/
theorem squares_mod_four (H : Dyadic ρ) (surj : Function.Surjective ρ)
    {Y Z : R} (hu : IsUnit (ρ X)) (hY : 4 ∣ X-Y) (hZ : 4 ∣ X-Z)
    (h : IsSquare (X*Y*Z)) : SquareModFour X ∧ SquareModFour Y ∧ SquareModFour Z := by
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨m,rfl⟩ := surj a
  obtain ⟨d,hd⟩ := (H.ker (X*m-1)).mp (by rw [map_sub,map_mul,map_one,ha,sub_self])
  obtain ⟨y,hy⟩ := hY
  obtain ⟨z,hz⟩ := hZ
  obtain ⟨w,hw⟩ := h
  let E := m^2 * X * (X*z + Z*y) - X * (d+d^2)
  have he : X-(m*w)^2 = 4*E := by
    unfold E
    linear_combination m^2*hw - X*(X*m+1+2*d)*hd + m^2*X*Z*hy + m^2*X^2*hz
  refine ⟨⟨m*w,E,he⟩, ⟨m*w,E-y,?_⟩, ⟨m*w,E-z,?_⟩⟩
  · linear_combination he - hy
  · linear_combination he - hz

/-- Two global arithmetic inputs. The first is Kummer injectivity for
the scaled points, the second the obstruction on their explicit halves. -/
structure Arithmetic (ρ : R →+* B) (r t : R) (O : B × B →+ W) : Prop where
  lift : ∀ n X, IsUnit (ρ X) → Scaled r t n X →
    SquareModFour X → SquareModFour (X-4*(4^n*r)) → SquareModFour (X-4*(4^n*t)) →
    ∃ U V Z, Roots r t n X U V Z
  obstruction : ∀ n X U V Z i j, IsUnit (ρ X) → Roots r t n X U V Z →
    Ratio ρ U V i → Ratio ρ U Z j → O (i,j) = 0

theorem extract (H : Dyadic ρ) (surj : Function.Surjective ρ)
    (arith : Arithmetic ρ r t O) {n : ℕ} (hu : IsUnit (ρ X)) (hp : Scaled r t n X) :
    ∃ U V Z i j, Roots r t n X U V Z ∧ Ratio ρ U V i ∧ Ratio ρ U Z j ∧
      AS i * ρ X = ρ (4^n*r) ∧ AS j * ρ X = ρ (4^n*t) ∧ O (i,j) = 0 := by
  have h (s : R) : 4 ∣ X - (X-4*(4^n*s)) := by
    rw [sub_sub_cancel]
    exact dvd_mul_right _ _
  obtain ⟨a,b,c⟩ := squares_mod_four H surj hu (h r) (h t) hp
  obtain ⟨U,V,Z,roots⟩ := arith.lift n X hu hp a b c
  have hu' : IsUnit (ρ (U^2)) := by rw [roots.1]; exact hu
  obtain ⟨i,hi,hR⟩ := ratio_equation H
    (show U^2 - V^2 = 4*(4^n*r) by rw [roots.1,roots.2.1,sub_sub_cancel]) hu'
  obtain ⟨j,hj,hT⟩ := ratio_equation H
    (show U^2 - Z^2 = 4*(4^n*t) by rw [roots.1,roots.2.2,sub_sub_cancel]) hu'
  rw [roots.1] at hR hT
  exact ⟨U,V,Z,i,j,roots,hi,hj,hR,hT,arith.obstruction _ _ _ _ _ _ _ hu roots hi hj⟩

theorem descend (H : Dyadic ρ) (surj : Function.Surjective ρ)
    (arith : Arithmetic ρ r t O) (rigid : Rigid O I J)
    {n : ℕ} (hu : IsUnit (ρ X)) (hp : Scaled r t (n+1) X) :
    ∃ X', Scaled r t n X' ∧ ρ X' = ρ X := by
  obtain ⟨U,V,Z,i,j,roots,hi,hj,hR,hT,hO⟩ := extract H surj arith hu hp
  have h4 : (4:B) = 0 := by rw [show (4:B) = 2*2 by ring, H.char, zero_mul]
  have vanish {a : B} {s : R} (h : a*ρ X = ρ (4^(n+1)*s)) : a = 0 := by
    apply hu.mul_right_cancel
    rw [h, pow_succ',map_mul,map_mul,map_ofNat,h4,zero_mul,zero_mul,zero_mul]
  exact integral_step H roots hi hj (torsion_constant rigid (vanish hR) (vanish hT) hO)

/-- A unit X at depth n+1 yields one with the same residue at depth one. -/
theorem to_depth_one (H : Dyadic ρ) (surj : Function.Surjective ρ)
    (arith : Arithmetic ρ r t O) (rigid : Rigid O I J)
    {n : ℕ} (hu : IsUnit (ρ X)) (hp : Scaled r t n X) :
    ∃ X', Scaled r t 0 X' ∧ ρ X' = ρ X := by
  induction n generalizing X with
  | zero => exact ⟨X,hp,rfl⟩
  | succ n ih =>
    obtain ⟨Y,hY,hYX⟩ := descend H surj arith rigid hu hp
    obtain ⟨Z,hZ,hZY⟩ := ih (hYX.symm ▸ hu) hY
    exact ⟨Z,hZ,hZY.trans hYX⟩

theorem uniform_rejection (H : Dyadic ρ) (surj : Function.Surjective ρ)
    (arith : Arithmetic ρ r t O) (rigid : Rigid O I J)
    (hL : IsUnit L) (hr : r₀*L = ρ r) (ht : t₀*L = ρ t)
    (reject : Reject O 0 0 r₀ t₀) (n : ℕ) (hX : ρ X = L) :
    ¬ Scaled r t n X := by
  intro hp
  obtain ⟨Y,hY,hYX⟩ := to_depth_one H surj arith rigid (hX.symm ▸ hL) hp
  have hYL := hYX.trans hX
  obtain ⟨_,_,_,i,j,_,_,_,hR,hT,hO⟩ := extract H surj arith (hYL.symm ▸ hL) hY
  apply reject_unshifted H.char reject
  refine ⟨i,j,hL.mul_right_cancel ?_,hL.mul_right_cancel ?_,hO⟩
  · rw [hr,← hYL,hR,pow_zero,one_mul]
  · rw [ht,← hYL,hT,pow_zero,one_mul]

theorem uniform_of_rank [Finite B] [Finite W] [Nontrivial B]
    (H : Dyadic ρ) (surj : Function.Surjective ρ)
    (arith : Arithmetic ρ r t O)
    (hc : O (I,J) = 0) (hx : O (1,0) = 0) (hy : O (0,1) = 0)
    (rank : Nat.card (columns H.char O I J).range * 8 = Nat.card (bits H.char)^3)
    (hL : IsUnit L) (hr : r₀*L = ρ r) (ht : t₀*L = ρ t)
    (reject : Reject O 0 0 r₀ t₀) (n : ℕ) (hX : ρ X = L) :
    ¬ Scaled r t n X :=
  uniform_rejection H surj arith (rigid_of_rank H.char O I J hc hx hy rank)
    hL hr ht reject n hX

end FirstPrimes.BinarySync
