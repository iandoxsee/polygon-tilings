import FirstPrimes.GridBoundary

namespace FirstPrimes.GridLaw
open FirstPrimes.FinitePath FirstPrimes.GridBoundary Finset

theorem pair (r s t M : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (size : M = r*s*t) :
    12*(r:ℚ)*(∑ i : Fin M, mid (t*r) i.val * mid (r*s) i.val) =
      (r:ℚ)^2 * (s.gcd t:ℚ)^2 - 1 := by
  let g := s.gcd t
  let R := t/g
  let T := s/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have a : g*R=t := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have b : g*T=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have p : 0 < R := Nat.pos_of_mul_pos_left (a.symm ▸ ht : 0 < g*R)
  have q : 0 < T := Nat.pos_of_mul_pos_left (b.symm ▸ hs : 0 < g*T)
  letI : NeZero R := ⟨p.ne'⟩
  letI : NeZero T := ⟨q.ne'⟩
  have c : R.Coprime T := (Nat.coprime_div_gcd_div_gcd hg).symm
  have e := midpoint_moment (r*g) R T g M r (by positivity) c (by push_cast;rfl)
    (by rw [size,← a,← b];ring)
  rw [show r*g*R = t*r by rw [mul_assoc,a,mul_comm],show r*g*T = r*s by rw [mul_assoc,b],
    Nat.cast_mul,mul_pow] at e
  exact e

theorem three (r s t : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (co : r.Coprime s) :
    12*((r:ℚ)*s*t)*(S r s t + S s t r + S t r s + 1/4) =
      (r:ℚ)^2*(s.gcd t:ℚ)^2 + (s:ℚ)^2*(t.gcd r:ℚ)^2 + (t:ℚ)^2 := by
  let M := r*s*t
  have pm : 0 < M := by unfold M;positivity
  letI : NeZero M := ⟨pm.ne'⟩
  have a : M = r*s*t := rfl
  have b : M = s*t*r := by rw [a];ring
  have c : M = t*r*s := by rw [a];ring
  have q : (M:ℚ) = r*(s:ℚ)*t := by rw [a];push_cast;rfl
  have h := reciprocity (ι:=Fin M) (fun i => mid (s*t) i.val) (fun i => mid (t*r) i.val)
    (fun i => mid (r*s) i.val) (fun i => saw (s*t) i.val) (fun i => saw (t*r) i.val)
    (fun i => saw (r*s) i.val) (fun i => hit (s*t) i.val) (fun i => hit (t*r) i.val)
    (fun i => hit (r*s) i.val) r s t M _ _ _ (by simp) q.symm (by positivity)
    (pair r s t M hr hs ht a) (pair s t r M hs ht hr b) (pair t r s M ht hr hs c)
  have g := grid_regroup (s*t) (t*r) (r*s) M (by positivity) (by positivity) (by positivity)
    (b ▸ dvd_mul_right _ _) (c ▸ dvd_mul_right _ _) (a ▸ dvd_mul_right _ _)
  have f (i j : ℕ) (e : M = j*i) (hi : 0 < i) (hj : 0 < j) :
      (i:ℚ)/(2*M) = 1/(2*j) := by
    have pi : (0:ℚ) < i := by exact_mod_cast hi
    have pj : (0:ℚ) < j := by exact_mod_cast hj
    rw [e,Nat.cast_mul]
    field_simp
  rw [f r _ b hr (by positivity),f s _ c hs (by positivity),f t _ a ht (by positivity)] at h
  specialize h g
  dsimp only at h
  rw [boundary r s t M hr hs ht a,boundary s t r M hs ht hr b,boundary t r s M ht hr hs c,
    GridBoundary.triple r s t M hr hs ht a co,co.gcd_eq_one,Nat.cast_one,one_pow,mul_one,q] at h
  exact h

end FirstPrimes.GridLaw
