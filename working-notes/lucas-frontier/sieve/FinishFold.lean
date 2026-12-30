import BoundaryFree
namespace FirstPrimes.RoughLift

/-- Rounding v/s to the nearest even integer, including exact division. -/
theorem nearestEven (v s : ℕ) (lt : s<v) (pos : 0<s) (par : v%2 ≠ s%2) :
    ∃ k z : ℕ, 1≤k ∧ z<s ∧ (v=2*k*s+z ∨ 2*k*s=v+z) := by
  let k := (v+s)/(2*s)
  let r := (v+s)%(2*s)
  have eq : 2*k*s+r=v+s := by
    rw [show 2*k*s=2*s*k by ring]
    exact Nat.div_add_mod _ _
  have up : r < 2*s := Nat.mod_lt _ (by omega)
  have pk : 1≤k := by
    exact (Nat.le_div_iff_mul_le (by omega : 0<2*s)).mpr (by omega)
  have pr : 0<r := by
    rw [mul_assoc] at eq
    omega
  by_cases h : s ≤ r
  · exact ⟨k,r-s,pk,by omega,.inl (by omega)⟩
  · exact ⟨k,s-r,pk,by omega,.inr (by omega)⟩

theorem Walk.parity {L u t x v s a b : ℕ} (path : Walk L u t x v s a b)
    (par : L%2 ≠ u%2) : v%2 ≠ s%2 := by
  induction path with
  | start => exact par
  | step _ _ _ _ e ih =>
    rcases e with ⟨e,_⟩|⟨e,_⟩ <;> rw [mul_assoc] at e <;> omega

theorem Walk.shift {L u t x v s a b : ℕ} (path : Walk L u t x v s a b) (h : ℕ) :
    Walk L u (t+h) (x+u*h) v s (a+v*h) (b+s*h) := by
  induction path with
  | start => rw [←Nat.mul_add]; exact .start
  | step _ hk p lt e ih =>
    apply Walk.step ih hk p lt
    rcases e with ⟨e,w⟩|⟨e,w⟩
    · exact .inl ⟨e, by rw [e,w];ring⟩
    · exact .inr ⟨e, by rw [mul_add,← mul_assoc, e,w];ring⟩

/-- The sign of the remainder of the values agrees with the one chosen
on slopes. No extra comparison hypothesis enters. -/
theorem actualStep (v s a b k z D : ℕ) (det : Det v s a b D) (big : D<b)
    (pos : 0<s) (p : 0<z) (e : v=k*s+z ∨ k*s=v+z) :
    ∃ c, (v=k*s+z ∧ a=k*b+c) ∨ (k*s=v+z ∧ k*b=a+c) := by
  have bd : b ≤ z*b := by simpa using Nat.mul_le_mul_right b p
  rcases e with e|e
  · have h : k*b ≤ a := by
      apply Nat.le_of_mul_le_mul_left _ pos
      rcases det with d|d <;> rw [e] at d <;> linarith only [bd,d,big]
    exact ⟨a-k*b,.inl ⟨e,by omega⟩⟩
  · have h : a ≤ k*b := by
      apply Nat.le_of_mul_le_mul_left _ pos
      have he := congrArg (· * b) e
      rcases det with d|d <;> linarith only [he,bd,d,big]
    exact ⟨k*b-a,.inr ⟨e,by omega⟩⟩

/-- At the last fold c is a positive divisor of the determinant. -/
theorem lastStep {v s a b k D M : ℕ} (det : Det v s a b D)
    (pd : 0<D) (e : v=2*k*s) (ha : a ≡ v [MOD M]) (hb : b ≡ s [MOD M]) :
    ∃ c, 0<c ∧ s*c=D ∧ M ∣ c ∧ (a=2*k*b+c ∨ 2*k*b=a+c) := by
  have cc : a ≡ 2*k*b [MOD M] := ha.trans (by rw [e];exact (hb.mul_left _).symm)
  rcases le_total (2*k*b) a with h|h
  · let c := a-2*k*b
    have eq : a=2*k*b+c := by unfold c; omega
    have prod : s*c=D := by
      rcases det with d|d <;> rw [e,eq] at d <;> linarith [Nat.zero_le (s*c)]
    have pc : 0<c := Nat.pos_of_mul_pos_left (prod.symm ▸ pd)
    exact ⟨c,pc,prod,(Nat.modEq_iff_dvd' h).mp cc.symm,.inl eq⟩
  · let c := 2*k*b-a
    have eq : 2*k*b=a+c := by unfold c; omega
    have prod : s*c=D := by
      have ee : v*b=s*(a+c) := by rw [←eq,e];ring
      rcases det with d|d <;> rw [ee] at d <;> linarith [Nat.zero_le (s*c)]
    have pc : 0<c := Nat.pos_of_mul_pos_left (prod.symm ▸ pd)
    exact ⟨c,pc,prod,(Nat.modEq_iff_dvd' h).mp cc,.inr eq⟩


/-- Starting from any positive state we can finish. -/
theorem finish {L u t x M E : ℕ}
    (lp : 1≤L) (hp : 0<u) (lt : u<L) (par : L%2 ≠ u%2)
    (init : x=u*t+E ∨ x+E=u*t) (hm : t ≡ 1 [MOD M]) (em : M ∣ E)
    (ep : 0<E) (size : 2*(L*E)<t) :
    ∃ v s a b k c, Walk L u t x v s a b ∧ v=2*k*s ∧
      0<c ∧ s*c=L*E ∧ M ∣ c ∧ (a=2*k*b+c ∨ 2*k*b=a+c) := by
  have go (s : ℕ) : ∀ v a b, Walk L u t x v s a b →
      ∃ i j A B k c, Walk L u t x i j A B ∧ i=2*k*j ∧
      0<c ∧ j*c=L*E ∧ M ∣ c ∧ (A=2*k*B+c ∨ 2*k*B=A+c) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro v a b path
      obtain ⟨_,_,sp,sv,det,_,sb,ha,hb,_⟩ := path.data lp hp lt init hm em
      have tb : t≤s*t := by simpa using Nat.mul_le_mul_right t sp
      obtain ⟨k,z,pk,hz,eq⟩ := nearestEven v s sv sp (path.parity par)
      by_cases zp : z=0
      · have ve : v=2*k*s := by omega
        obtain ⟨c,pc,prod,div,sign⟩ := lastStep det (Nat.mul_pos lp ep) ve ha hb
        exact ⟨v,s,a,b,k,c,path,ve,pc,prod,div,sign⟩
      · obtain ⟨c,hc⟩ := actualStep v s a b (2*k) z _ det (by omega) sp (by omega) eq
        exact ih z hz s b c (.step path pk (by omega) hz hc)
  exact go u L (L*t) x .start

/-- A concrete endpoint repeats on shifting t by any multiple of 2Δ.
This statement does not assume a terminal state exists. -/
theorem repeatEndpoint {L u t x M E h : ℕ}
    (lp : 1≤L) (hp : 0<u) (lt : u<L) (par : L%2 ≠ u%2)
    (init : x=u*t+E ∨ x+E=u*t) (hm : t ≡ 1 [MOD M]) (em : M ∣ E)
    (ep : 0<E) (size : 2*(L*E)<t) (period : 2*(L*E) ∣ h) :
    ∃ v s a b k c, Walk L u t x v s a b ∧
      Walk L u (t+h) (x+u*h) v s (a+v*h) (b+s*h) ∧
      v=2*k*s ∧ 0<c ∧ M ∣ c ∧ (a=2*k*b+c ∨ 2*k*b=a+c) ∧
      (a+v*h=2*k*(b+s*h)+c ∨ 2*k*(b+s*h)=a+v*h+c) ∧
      b+s*h ≡ b [MOD 2*c] := by
  obtain ⟨v,s,a,b,k,c,path,ve,cp,prod,cm,rel⟩ := finish lp hp lt par init hm em ep size
  refine ⟨v,s,a,b,k,c,path,path.shift h,ve,cp,cm,rel,?_,?_⟩
  · rw [ve]
    rcases rel with e|e
    · left; rw [e];ring
    · right; rw [mul_add,e];ring
  · have div : 2*c ∣ 2*(L*E) := ⟨s,by rw [←prod];ring⟩
    have hh := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (div.trans period) s)
    simpa using hh.add_left b

#print axioms nearestEven
#print axioms finish
#print axioms repeatEndpoint
end FirstPrimes.RoughLift
