import SignIntervals
namespace FirstPrimes.CosMask

/-- A signed least absolute representative of n/M modulo p. -/
def representative (p M n : ℕ) (y : ℤ) : Prop :=
  (M:ℤ)*y ≡ (n:ℤ) [ZMOD (p:ℤ)] ∧ -(p:ℤ)<2*y ∧ 2*y<(p:ℤ)

theorem nearest {p M c n : ℕ} (hp : p%2=1) (hm : 0<M) (he : M%2=0)
    (hn : n<p) (inv : c*p≡1 [MOD 2*M]) :
    ∃ y : ℤ, representative p M n y ∧
      (y.natAbs:ℤ)%2=quotient M c 0 (M/2-1) n %2 := by
  have a : 1≤c*p := by
    by_contra! h
    rw [show c*p=0 by omega] at inv
    exact absurd (inv.eq_of_lt_of_lt (by omega) (by omega)) (by decide)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' a).mp inv.symm
  have eq : (c:ℤ)*p=1+2*M*u := by exact_mod_cast (show c*p=1+2*M*u by omega)
  let w := M/2-1
  let q := quotient M c 0 w n
  let r := residue M c 0 w n
  have div : (M:ℤ)*q+r=c*(n:ℤ)+w := by
    dsimp [q,r,quotient,residue]
    rw [zero_add]
    exact_mod_cast Nat.div_add_mod (c*n+w) M
  let y := q*p - 2*u*(n:ℤ)
  have iden : (M:ℤ)*y=(n:ℤ)+p*(w-(r:ℤ)) := by
    dsimp [y]
    linear_combination (p:ℤ)*div+(n:ℤ)*eq
  have hr : r<M := Nat.mod_lt _ hm
  have hw : 2*w+2=M := by unfold w; omega
  have pm : 0<(M:ℤ) := by omega
  have pp : 0<(p:ℤ) := by omega
  refine ⟨y,⟨?_,?_,?_⟩,?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨(r:ℤ)-w,by linear_combination -iden⟩
  · apply lt_of_mul_lt_mul_left _ (le_of_lt pm)
    have h := mul_le_mul_of_nonneg_left
      (show -(M:ℤ)≤2*((w:ℤ)-r) by omega) (le_of_lt pp)
    by_cases e : n=0
    · have t : r=w := by simp [r,residue,e,Nat.mod_eq_of_lt (show w<M by omega)]
      rw [t] at iden
      nlinarith
    have : 0<(n:ℤ) := by omega
    nlinarith
  · apply lt_of_mul_lt_mul_left _ (le_of_lt pm)
    have h := mul_le_mul_of_nonneg_left
      (show 2*((w:ℤ)-r)≤(M:ℤ)-2 by omega) (le_of_lt pp)
    nlinarith
  · have t : y = q+2*(q*((p:ℤ)/2)-u*(n:ℤ)) := by
      dsimp [y]
      have d : (p:ℤ)=2*((p:ℤ)/2)+1 := by omega
      linear_combination q*d
    change _ = q%2
    omega

lemma mask_link {L x : ℕ} (pos : 0<L) (hx : x%2=1) :
    (↑((x+(2*L-1))/(4*L):ℕ):ℤ)%2=mask L x := by
  obtain ⟨a,_,t,h⟩ := centered_data pos hx
  let q := (x+(2*L-1))/(4*L)
  let r := (x+(2*L-1))%(4*L)
  have g : (r:ℤ)+4*L*q=x+(↑(2*L-1:ℕ):ℤ) := by
    dsimp [q,r]
    exact_mod_cast Nat.mod_add_div (x+(2*L-1)) (4*L)
  have b : r<4*L := Nat.mod_lt _ (by omega)
  let z := (q:ℤ)-mask L x-2*t
  have d : 4*(L:ℤ)*z=centered L x+(↑(2*L-1:ℕ):ℤ)-r := by
    dsimp [z]
    linear_combination h+g
  have hz : z=0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with e|e
    · have m := mul_le_mul_of_nonneg_left (show z≤-1 by omega) (show 0≤4*(L:ℤ) by omega)
      omega
    · have m := mul_le_mul_of_nonneg_left (show 1≤z by omega) (show 0≤4*(L:ℤ) by omega)
      omega
  change (q:ℤ)%2=_
  dsimp [z] at hz
  unfold mask at *
  split_ifs at * <;> omega
end FirstPrimes.CosMask
