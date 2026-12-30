import RoughLift
namespace FirstPrimes.RoughLift

/-- Positive states along even-quotient Euclidean descent. The last step to
zero is not included, since it produces a constant denominator. -/
inductive TailReach (V u : ℕ) : ℕ → ℕ → Prop where
  | start : TailReach V u V u
  | step {v s z k : ℕ} : TailReach V u v s → 1 ≤ k → 0 < z → z < s →
      (v = 2*k*s + z ∨ 2*k*s = v + z) → TailReach V u s z


/-- The inverse matrix of the descent. The top row is strictly dominant,
its sum is odd, and the determinant records reflection. -/
private theorem matrix {V u v s : ℕ} (reach : TailReach V u v s)
    (lt : u < V) (par : V%2 ≠ u%2) :
    s < v ∧ v%2 ≠ s%2 ∧ ∃ A B D E : ℤ,
    -A < B ∧ B < A ∧ (A+B)%2 = 1 ∧
    (V:ℤ) = A*v + B*s ∧ (u:ℤ) = D*v + E*s ∧
    (A*E-B*D=1 ∨ A*E-B*D= -1) := by
  induction reach with
  | start =>
    exact ⟨lt, par, 1,0,0,1, by decide, by decide, by decide, by simp, by simp,
      .inl (by decide)⟩
  | @step v s z k _ hk _ hs step ih =>
    obtain ⟨_,par',A,B,D,E,lo,hi,odd,top,bot,det⟩ := ih
    have scale := Int.mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega)
      (show 0 ≤ A by omega)
    have even : 2*k*s = 2*(k*s) := by ring
    refine ⟨hs, by omega, ?_⟩
    rcases step with h|h
    · have h' : (v:ℤ) = 2*k*s+z := by rw [h];simp
      refine ⟨2*k*A+B, A, 2*k*D+E, D, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [mul_assoc];omega
      · rw [mul_assoc];omega
      · rw [mul_assoc];omega
      · rw [top,h'];ring
      · rw [bot,h'];ring
      · have : (2*(k:ℤ)*A+B)*D-A*(2*k*D+E) = -(A*E-B*D) := by ring
        omega
    · have h' : (v:ℤ) = 2*k*s-z := by
        have : (2:ℤ)*k*s = v+z := by exact_mod_cast h
        omega
      refine ⟨2*k*A+B, -A, 2*k*D+E, -D, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [mul_assoc];omega
      · rw [mul_assoc];omega
      · rw [mul_assoc];omega
      · rw [top,h'];ring
      · rw [bot,h'];ring
      · have : (2*(k:ℤ)*A+B)*(-D)-(-A)*(2*k*D+E) = A*E-B*D := by ring
        omega

private theorem oddCoprime {x : ℕ} (h : x%2=1) : Nat.Coprime 2 x := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec, h]
  decide


private theorem reduceOdd {y c l : ℤ} (cp : 0<c) (bd : -2*c ≤ y ∧ y ≤ 2*c)
    (eq : y=l*c) (odd : l%2=1) : y=c ∨ y= -c := by
  have hi : l<3 := by
    by_contra h
    have := Int.mul_le_mul_of_nonneg_right (show 3 ≤ l by omega) (show 0≤c by omega)
    omega
  have lo : -3<l := by
    by_contra h
    have := Int.mul_le_mul_of_nonneg_right (show l ≤ -3 by omega) (show 0≤c by omega)
    omega
  rcases show l=1 ∨ l= -1 by omega with h|h <;> rw [h] at eq <;> omega

private theorem shortRelation (a b u c : ℕ) (t D : ℤ)
    (cp : 0<c) (ce : c%2=0) (bo : b%2=1)
    (small : a+b ≤ 2*c) (sign : t=1 ∨ t= -1)
    (hu : u % (2*c) = c-1 ∨ u % (2*c) = c+1)
    (eq : (a:ℤ)*u - t*b = D*(2*c)) :
    a+b=c ∨ a=b+c ∨ b=a+c := by
  let j : ℤ := u / (2*c) -- integer division
  have q : ∃ e : ℤ, (e=1 ∨ e= -1) ∧ (u:ℤ)=(2*j+1)*c+e := by
    have div := Nat.mod_add_div u (2*c)
    have hj : j = ↑(u/(2*c)) := by simp [j]
    rw [hj]
    have aux : (u:ℤ) = ↑(u%(2*c)) + 2*c*↑(u/(2*c)) := by exact_mod_cast div.symm
    rcases hu with h|h
    · exact ⟨-1,.inr rfl, by rw [aux,h,Int.natCast_sub cp];simp;ring⟩
    · exact ⟨1,.inl rfl, by rw [aux,h];simp;ring⟩
  obtain ⟨e,es,ue⟩ := q
  let l : ℤ := a*(2*j+1) - 2*D
  have reduced : t*b-e*a=l*c := by
    rw [ue] at eq
    dsimp [l]
    calc
      _ = t*b-e*a + (a*((2*j+1)*c+e) - t*b - D*(2*c)) := by rw [eq];ring
      _ = _ := by ring
  have even : (l*c)%2=0 := by rw [Int.mul_emod, show (c:ℤ)%2=0 by omega]; simp
  have ao : (a:ℤ)%2=1 := by
    rcases sign with rfl|rfl <;> rcases es with rfl|rfl <;> omega
  have lo : l%2=1 := by
    dsimp [l]
    rw [show (a:ℤ)*(2*j+1) = 2*(a*j)+a by ring]
    omega
  have bd : -2*(c:ℤ) ≤ t*b-e*a ∧ t*b-e*a ≤ 2*(c:ℤ) := by
    rcases sign with rfl|rfl <;> rcases es with rfl|rfl <;> omega
  have hr := reduceOdd (by omega : 0 < (c:ℤ)) bd reduced lo
  rcases sign with rfl|rfl <;> rcases es with rfl|rfl <;> omega


private theorem parityU {C u : ℕ} (ce : C%2=0) (cp : 0<C)
    (hu : u % (2*C) = C-1 ∨ u % (2*C) = C+1) : u % 2 = 1 := by
  have := Nat.mod_add_div u (2*C)
  rw [mul_assoc] at this
  omega

private theorem common {a b C h w : ℕ} (hc : ∃ i : ℕ, C = 2^i)
    (bo : b%2=1) (eq : a*h+b*w=2*C) : a.Coprime b := by
  obtain ⟨i,rfl⟩ := hc
  have cop := oddCoprime bo
  have dvd : a.gcd b ∣ 2*2^i := by
    rw [←eq]
    exact Nat.dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) h)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) w)
  have div := Nat.dvd_gcd dvd (Nat.gcd_dvd_right a b)
  have y : Nat.gcd (2*2^i) b = 1 := (cop.symm.mul_right (cop.pow_left i).symm).symm
  rw [y] at div
  exact Nat.eq_one_of_dvd_one div

/-- The small-slope classification. This takes a genuine path, without
requiring a certificate for its inverse matrix or for the reduced variables. -/
theorem tailClassification (g C u v s b : ℕ)
    (hg : ∃ i : ℕ, g = 2^i) (hc : ∃ i : ℕ, C = 2^i)
    (ce : C % 2 = 0) (hu : u % (2*C) = C-1 ∨ u % (2*C) = C+1)
    (lt : u < 2*g*C) (path : TailReach (2*g*C) u v s)
    (sb : s=g*b) (bo : b%2=1) :
    b=1 ∨ b+1=C ∨ b=C+1 := by
  have gp : 0<g := by obtain ⟨i,hi⟩ := hg;rw [hi];exact Nat.pow_pos (by decide)
  have cp : 0<C := by obtain ⟨i,hi⟩ := hc;rw [hi];exact Nat.pow_pos (by decide)
  have uo := parityU ce cp hu
  obtain ⟨sv,par,A,B,D,E,lo,hi,odd,top,bot,det⟩ :=
    matrix path lt (by rw [mul_assoc];omega)
  have eg : (2*(g:ℤ)*C) = A*v+B*s := by simpa using top
  let t := A*E-B*D
  have eq : A*u-t*s = D*(2*g*C) := by
    dsimp [t]
    rw [bot,eg]; ring
  have divis : g ∣ A.toNat*u := by
    rw [←Int.natCast_dvd_natCast,Int.natCast_mul,Int.toNat_of_nonneg (show 0≤A by omega)]
    refine ⟨2*D*C+t*b,?_⟩
    rw [sb, Int.natCast_mul] at eq
    calc
      _ = D*(2*g*C)+t*(g*b) := by omega
      _ = _ := by ring
  have cop : g.Coprime u := by
    obtain ⟨i,hi'⟩ := hg
    rw [hi']; exact (oddCoprime uo).pow_left i
  obtain ⟨a,ha⟩ := cop.dvd_of_dvd_mul_right divis
  have he : A = (g:ℤ)*a := by
    have : (A.toNat:ℤ) = (g:ℤ)*a := by exact_mod_cast ha
    omega
  have ap : 0<a := by
    by_contra h
    rw [show a=0 by omega] at he
    simp at he; omega
  have gn : (g:ℤ) ≠ 0 := by omega
  have ur : (a:ℤ)*u - t*b = D*(2*C) := by
    apply mul_left_cancel₀ gn
    rw [he,sb, Int.natCast_mul] at eq
    calc
      _ = (g*a)*u-t*(g*b) := by ring
      _ = D*(2*g*C) := eq
      _ = _ := by ring
  let w := (A+B).toNat
  have we : (w:ℤ) = A+B := by dsimp [w];omega
  have er : a*(v-s)+b*w=2*C := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,
      Int.natCast_sub sv.le,we]
    apply mul_left_cancel₀ gn
    calc
      _ = (g*a)*v+B*(g*b) := by rw [he,sb,Int.natCast_mul];ring
      _ = 2*g*C := by rw [he,sb, Int.natCast_mul] at eg;exact eg.symm
      _ = _ := by simp; ring
  have small : a+b ≤ 2*C := by
    have := Nat.mul_le_mul_left a (by omega : 1 ≤ v-s)
    have := Nat.mul_le_mul_left b (by omega : 1 ≤ w)
    omega
  exact threeSlopes a b (v-s) w C (common hc bo er) ap (by omega)
    (by omega) (by omega) er (shortRelation a b u C t D cp ce bo small det hu ur)


/-- The choice of C rules out all ties on the positive tail, independently
of its length. -/
theorem tailNoTie (g C f u v s : ℕ) (hg : ∃ i : ℕ, g = 2^i)
    (hc : ∃ i : ℕ, C = 2^i) (ce : C % 2 = 0) (bound : f > 3)
    (fo : f%2=1) (avoid : ¬ f ∣ C-1 ∧ ¬ f ∣ C+1)
    (hu : u % (2*C) = C-1 ∨ u % (2*C) = C+1)
    (lt : u < 2*g*C) (path : TailReach (2*g*C) u v s) :
    ¬ ∃ n : ℕ, s = (g*f)*(2*n+1) := by
  rintro ⟨n,h⟩
  rw [mul_assoc] at h
  have odd : f*(2*n+1)%2=1 := by rw [Nat.mul_mod,fo];omega
  have cl := tailClassification g C u v s _ hg hc ce hu lt path h odd
  rcases cl with one|minus|plus
  · have := Nat.le_of_dvd (by decide : 0 < 1) (show f ∣ 1 from ⟨2*n+1,one.symm⟩)
    omega
  · exact avoid.1 ⟨2*n+1,by omega⟩
  · exact avoid.2 ⟨2*n+1,plus.symm⟩

#print axioms tailClassification
#print axioms tailNoTie
end FirstPrimes.RoughLift
