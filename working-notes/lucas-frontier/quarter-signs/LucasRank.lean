import LucasLift
open LayerPrimitive
namespace LucasRank
variable {r n : Nat} {P Q : Int}

theorem count (k m : Nat) (f : Nat → Nat)
    (bd : ∀ i, i < k → f i < m)
    (inj : ∀ i j, i < j → j < k → f i ≠ f j) : k ≤ m := by
  induction k generalizing m f with
  | zero => omega
  | succ k ih =>
    have b := bd k (by omega)
    let g := fun i => if f i = m-1 then f k else f i
    have b1 : ∀ i, i < k → g i < m-1 := by
      intro i t
      have := bd i (by omega)
      have := inj i k t (by omega)
      dsimp [g]
      split <;> omega
    have h : ∀ i j, i < j → j < k → g i ≠ g j := by
      intro i j a z
      have := inj i k (by omega) (by omega)
      have := inj j k z (by omega)
      have := inj i j a (by omega)
      dsimp [g]
      split <;> split <;> omega
    have := ih (m-1) g b1 h
    omega

theorem solve (hr : Prime r) (x y : Int) (hx : ¬ (r:Int) ∣ x) :
    ∃ z : Nat, z < r ∧ (r:Int) ∣ y-x*z := by
  let f (i : Nat) := ((if i=r then y else x*i) % (r:Int)).toNat
  have pos : 0 < (r:Int) := by have := hr.1;omega
  have bd : ∀ i, i < r+1 → f i < r := by
    intro i _
    dsimp [f]
    have := Int.emod_lt_of_pos (if i=r then y else x*i) pos
    omega
  apply Classical.byContradiction
  intro no
  suffices r+1 ≤ r by omega
  apply count _ _ f bd
  intro i j a b e
  have m : (if j=r then y else x*j) % r = (x*i) % (r:Int) := by
    have := Int.emod_nonneg (if j=r then y else x*j) (by omega : (r:Int) ≠ 0)
    have := Int.emod_nonneg (x*i) (by omega : (r:Int) ≠ 0)
    simp only [f,if_neg (by omega : i≠r)] at e
    omega
  have d := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp m)
  split at d
  · exact no ⟨i,by omega,d⟩
  rw [←Int.mul_sub] at d
  have v := cast_dvd.mpr ((hr.zsplit d).resolve_left hx)
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) v

theorem det (P Q : Int) (n k : Nat) :
    U P Q (n+k) * U P Q (k+1) - U P Q k * U P Q (n+k+1) =
    Q^k * U P Q n := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    rw [recU k, Nat.add_succ, recU (n+k), Int.pow_succ]
    grind

theorem cross {x y z v : Int} {a : Nat}
    (h : (r:Int) ∣ y-x*a) (j : (r:Int) ∣ v-z*a) :
    (r:Int) ∣ z*y-x*v := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨u,hu⟩ := j
  exact ⟨z*l-x*u,by grind⟩

theorem unitQ (hr : Prime r) (hd : ¬(r:Int) ∣ P^2-4*Q)
    (hn : 0<n) (h : (r:Int) ∣ U P Q n) : ¬ (r:Int) ∣ Q := by
  intro u
  apply adj hr hd n h
  cases n with
  | zero => omega
  | succ k =>
    rw [recU]
    exact Int.dvd_sub (Int.dvd_trans h (Int.dvd_mul_left _ _))
      (Int.dvd_trans u (Int.dvd_mul_right _ _))

theorem slopes (hr : Prime r) (hd : ¬(r:Int) ∣ P^2-4*Q) (hn : 0<n)
    (h : (r:Int) ∣ U P Q n)
    (first : ∀ j, 0 < j → j < n → ¬(r:Int) ∣ U P Q j) :
    ∃ f : Nat → Nat, (∀ i, i < n-1 → f i < r) ∧
    (∀ i, i < n-1 → (r:Int) ∣ U P Q (i+2)-U P Q (i+1)*f i) ∧
    (∀ i j, i < j → j < n-1 → f i ≠ f j) := by
  have all (i : Nat) : ∃ z : Nat, i<n-1 → z<r ∧
      (r:Int) ∣ U P Q (i+2)-U P Q (i+1)*z := by
    by_cases e : i<n-1
    · obtain ⟨z,v⟩ := solve hr _ (U P Q (i+2)) (first (i+1) (by omega) (by omega))
      exact ⟨z,fun _ => v⟩
    exact ⟨0, fun t => False.elim (e t)⟩
  let f := fun i => Classical.choose (all i)
  have good := fun i hi => Classical.choose_spec (all i) hi
  refine ⟨f,fun i hi => (good i hi).1, fun i hi => (good i hi).2,?_⟩
  intro i j a b e
  have u : (r:Int) ∣ U P Q (i+2)-U P Q (i+1)*f i := (good i (by omega)).2
  rw [e] at u
  have t := cross u (good j b).2
  have l := det P Q (j-i) (i+1)
  rw [show j-i+(i+1)=j+1 by omega] at l
  rw [l] at t
  rcases hr.zsplit t with v|v
  · apply hr.powfree (fun d => unitQ hr hd hn h (cast_dvd.mp d)) (i+1)
    rw [←Int.natAbs_pow,cast_dvd]
    exact v
  exact first _ (by omega) (by omega) v

theorem rank_bound (hr : Prime r) (hd : ¬(r:Int) ∣ P^2-4*Q) (hn : 0<n)
    (h : (r:Int) ∣ U P Q n)
    (first : ∀ j, 0 < j → j < n → ¬(r:Int) ∣ U P Q j) : n ≤ r+1 := by
  obtain ⟨f,b,_,i⟩ := slopes hr hd hn h first
  have := count _ _ f b i
  omega

theorem no_half (hr : Prime r) (hd : ¬(r:Int) ∣ P^2-4*Q)
    (h : (r:Int) ∣ U P Q r)
    (first : ∀ j, 0 < j → j < r → ¬(r:Int) ∣ U P Q j)
    (nt : ¬r ∣ 2) {j : Nat} (hj : 0<j) (lt : j<r) :
    ¬(r:Int) ∣ 2*U P Q (j+1)-P*U P Q j := by
  intro t
  have z : (r:Int) ∣ U P Q (2*j) := by
    rw [Nat.two_mul,LucasLift.step,show U P Q j*U P Q (j+1)+U P Q j*(U P Q (j+1)-P*U P Q j)
      = U P Q j*(2*U P Q (j+1)-P*U P Q j) by grind]
    exact Int.dvd_trans t (Int.dvd_mul_left _ _)
  have l := (rankLaw hr hd (by have := hr.1;omega) h first _).mp z
  exact Nat.not_dvd_of_pos_of_lt hj lt ((hr.split l).resolve_left nt)

theorem extend {k : Nat} (f : Nat → Nat) (a : Nat)
    (bd : ∀ i, i<k → f i < r) (ba : a<r)
    (inj : ∀ i j, i<j → j<k → f i ≠ f j)
    (na : ∀ i, i<k → f i ≠ a) :
    let g := fun i => if i=k then a else f i
    (∀ i, i<k+1 → g i < r) ∧ (∀ i j, i<j → j<k+1 → g i ≠ g j) := by
  intro g
  constructor
  · intro i hi
    dsimp [g]
    split
    · exact ba
    exact bd i (by omega)
  intro i j l u
  simp only [g,if_neg (by omega : i≠k)]
  split
  · exact na i (by omega)
  exact inj i j l (by omega)

theorem not_self (hr : Prime r) (hd : ¬(r:Int) ∣ P^2-4*Q)
    (h : (r:Int) ∣ U P Q r)
    (first : ∀ j, 0 < j → j < r → ¬(r:Int) ∣ U P Q j) : False := by
  have gt := hr.1
  have neq : r ≠ 2 := by
    intro e
    have hp : (r:Int) ∣ P := by
      rw [e] at h ⊢
      simpa [U] using h
    apply hd
    rw [show P^2=P*P by grind]
    exact Int.dvd_sub (Int.dvd_trans hp (Int.dvd_mul_right _ _))
      (Int.dvd_trans (by rw [e];decide : (r:Int) ∣ 4) (Int.dvd_mul_right _ _))
  have nt : ¬r ∣ 2 := fun t => by have := Nat.le_of_dvd (by decide : 0<2) t;omega
  have two : ¬ (r:Int) ∣ 2 := fun d => nt (cast_dvd.mpr d)
  have p : ¬(r:Int) ∣ P := by simpa [U] using first 2 (by decide) (by omega)
  have uq := unitQ hr hd (by omega) h
  obtain ⟨f,b,u,i⟩ := slopes hr hd (by omega) h first
  obtain ⟨a,ab,ha⟩ := solve hr 2 P two
  obtain ⟨c,bc,hc⟩ := solve hr P (P^2-2*Q) p
  have ac : a ≠ c := by
    intro e
    rw [e] at ha
    have d := cross ha hc
    rw [show P*P-2*(P^2-2*Q) = -(P^2-4*Q) by grind] at d
    exact hd (by simpa using d)
  have na : ∀ j, j<r-1 → f j ≠ a := by
    intro j l e
    have m := u j l
    rw [e] at m
    have v := cross m ha
    rw [Int.mul_comm (U P Q (j+1)) P] at v
    exact no_half hr hd h first nt (by omega) (by omega) v
  have nc : ∀ j, j<r-1 → f j ≠ c := by
    intro j l e
    have m := u j l
    rw [e] at m
    have v := cross m hc
    rw [recU j,show P*(P*U P Q (j+1)-Q*U P Q j)-U P Q (j+1)*(P^2-2*Q)
      = Q*(2*U P Q (j+1)-P*U P Q j) by grind] at v
    have t := (hr.zsplit v).resolve_left uq
    by_cases z : j=0
    · subst j; simp only [U,Int.mul_one,Int.mul_zero,Int.sub_zero] at t
      exact two t
    exact no_half hr hd h first nt (by omega) (by omega) t
  let g := fun j => if j=r-1 then a else f j
  obtain ⟨b1,i1⟩ := extend f a b ab i na
  have ng : ∀ j, j<r-1+1 → g j ≠ c := by
    intro j l
    dsimp [g]
    split
    · exact ac
    exact nc j (by omega)
  obtain ⟨b2,i2⟩ := extend g c b1 bc i1 ng
  have := count _ _ _ b2 i2
  omega

theorem off_index (hr : Prime r) (hd : ¬(r:Int) ∣ P^2-4*Q)
    (hn : 0<n) (h : (r:Int) ∣ U P Q n)
    (first : ∀ j, 0 < j → j < n → ¬(r:Int) ∣ U P Q j) : ¬r ∣ n := by
  rintro ⟨k,e⟩
  have := rank_bound hr hd hn h first
  have := hr.1
  have l : n=r := by
    by_cases s : 2 ≤ k
    · have := Nat.mul_le_mul_left r s
      omega
    have one : k=1 := by
      by_cases z : k=0
      · rw [z,Nat.mul_zero] at e; omega
      omega
    rw [one,Nat.mul_one] at e
    exact e
  rw [l] at h first
  exact not_self hr hd h first

#print axioms rank_bound
#print axioms off_index
end LucasRank
