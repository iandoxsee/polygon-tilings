import FirstPrimes.PhaseComparison
import FirstPrimes.CycloProduct

/-! Folded doubling on real places and the exact remaining lattice inputs.
No Jacobi-symbol equality occurs in the input. -/
namespace FirstPrimes.LatticeBridge
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.RankFactors
open FirstPrimes.ExplicitComparison FirstPrimes.PhaseComparison
open FirstPrimes.TraceUnits FirstPrimes.SignAudit FirstPrimes.DropThree Finset

def places (m : ℕ) := (range m).filter (fun j => m.Coprime j ∧ 2*j<m)
def dbl (m j : ℕ) := if 4*j<m then 2*j else m-2*j
def left (m j : ℕ) : ZMod 2 := if m<6*j then 1 else 0
def other (m j : ℕ) : ZMod 2 := if 3*j<m then 1 else 0
def unitBit (m : ℕ) (x u : ℤ) (j : ℕ) := term m (x*u) j + term m x j

variable {m : ℕ}

theorem permute (o : Odd m) (g : ℕ → ZMod 2) :
    ∑ j ∈ places m, g j = ∑ j ∈ places m, g (dbl m j) := by
  have t := Nat.odd_iff.mp o
  have inj : Set.InjOn (dbl m) ↑(places m) := by
    intro i hi j hj e
    unfold dbl at e
    have := (mem_filter.mp hi).2.2
    have := (mem_filter.mp hj).2.2
    split_ifs at e <;> omega
  have im : (places m).image (dbl m) = places m := by
    apply eq_of_subset_of_card_le _ (card_image_iff.mpr inj).ge
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨_,co,l⟩ := mem_filter.mp hj
    have c := (Nat.coprime_two_right.mpr o).mul_right co
    unfold dbl
    split
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),c,by omega⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (Nat.coprime_self_sub_right l.le).mpr c,by omega⟩
  exact (congrArg (fun s => ∑ j ∈ s, g j) im.symm).trans (sum_image inj)

theorem flip (big : 3<m) (o : Odd m) (j : ℕ) (hj : j ∈ places m) :
    other m j + other m (dbl m j) = left m j := by
  obtain ⟨_,co,l⟩ := mem_filter.mp hj
  have t := Nat.odd_iff.mp o
  have ne : 3*j ≠ m := by
    intro e
    have d := co.dvd_of_dvd_mul_right (show m ∣ 3*j by rw [e])
    exact big.not_ge (Nat.le_of_dvd (by decide : 0<3) d)
  unfold other left dbl
  split_ifs <;> first | omega | decide

theorem fold (big : 3<m) (o : Odd m) (e z : ℕ → ZMod 2)
    (rel : ∀ j ∈ places m, z (dbl m j)=e j) :
    ∑ j ∈ places m, other m j*(e j+z j) = ∑ j ∈ places m, left m j*e j := by
  simp only [mul_add,sum_add_distrib]
  rw [permute o (fun j => other m j*z j),← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [rel _ hj,← add_mul,flip big o j hj]

theorem floors (m : ℕ) (x u : ℤ) :
    ∑ j ∈ places m, left m j*unitBit m x u j = interval m (x*u) + interval m x := by
  have eq : (range m).filter (fun j => m.Coprime j ∧ m<6*j ∧ 2*j<m) =
      (places m).filter (fun j => m<6*j) := by
    ext j;simp only [mem_filter,places];tauto
  unfold interval
  rw [eq,Int.cast_sum,Int.cast_sum,← sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [left,unitBit,term,ite_mul,one_mul,zero_mul]

theorem inverse_bit (big : 3<m) (o : Odd m) {x u : ℤ}
    (nx : ¬(m:ℤ) ∣ x) (ou : Odd u) (cu : u.natAbs.Coprime m) (j : ℕ) (hj : j ∈ places m) :
    unitBit m (x*↑((m+1)/2)) u (dbl m j) = unitBit m x u j := by
  let r := (m+1)/2
  have e : (r:ℤ)*2 = (m:ℤ)+1 := by
    rw [Nat.odd_iff] at o
    unfold r;omega
  obtain ⟨_,co,l⟩ := mem_filter.mp hj
  have eq : (j:ℤ) ≡ ↑(r*dbl m j) [ZMOD (m:ℤ)] ∨
      -(j:ℤ) ≡ ↑(r*dbl m j) [ZMOD (m:ℤ)] := by
    rw [Nat.cast_mul,dbl]
    split
    · left
      rw [Int.modEq_iff_dvd];push_cast
      exact ⟨j,by linear_combination (j:ℤ)*e⟩
    · right
      rw [Int.modEq_iff_dvd,Nat.cast_sub l.le];push_cast
      exact ⟨(r:ℤ)-j,by linear_combination -(j:ℤ)*e⟩
  have z := Window.congr_arg (by omega : 1<m) ou nx cu co eq
  unfold unitBit term
  unfold Window.delta term at z
  rw [Nat.cast_mul] at z
  change (↑(x*(r:ℤ)*u*↑(dbl m j)/(m:ℤ)):ZMod 2) + ↑(x*(r:ℤ)*↑(dbl m j)/(m:ℤ)) = _
  rw [mul_right_comm x (r:ℤ) u,mul_assoc (x*u),mul_assoc x (r:ℤ)]
  exact z

def ref (m : ℕ) (both : Bool) := if both then other m else left m
def bits (m : ℕ) (x u : ℤ) (both : Bool) :=
  if both then unitBit m x u + unitBit m (x*↑((m+1)/2)) u else unitBit m x u

theorem recover (big : 3<m) (o : Odd m) {x u : ℤ}
    (nx : ¬(m:ℤ) ∣ x) (ou : Odd u) (cu : u.natAbs.Coprime m) (both : Bool) :
    ∑ j ∈ places m, ref m both j * bits m x u both j =
      interval m (x*u) + interval m x := by
  cases both
  · exact floors m x u
  · exact (fold big o (unitBit m x u) _ (inverse_bit big o nx ou cu)).trans (floors m x u)

theorem odd_part {P C : ℤ} (h : Admissible P C) (a : ℕ) (big : 3<m) (o : Odd m) :
    Odd (part P C (2^a*m)) := by
  have l := Nat.le_mul_of_pos_left m (by positivity : 0<2^a)
  have no := CycloOrder.avoid_two (factors h) (by omega : 1<2^a*m)
    (CycloOrder.positive h.pos h.disc (by omega : 0<2^a*m)).ne' h.cop (dvd_mul_left m _)
    (by rw [Nat.odd_iff] at o;omega) big
  unfold A at no
  have d : ¬2 ∣ part P C (2^a*m) := by exact_mod_cast no
  rw [Nat.odd_iff];omega

/-- Arithmetic data still to be supplied by a formal lattice construction.
L and M absorb normalization by the two positive square roots. The same
T and U must work in both rows, as the two pairs agree modulo four.
The cyclic sums are nonzero by OddGauss.nonzero. -/
def FourSums (n m : ℕ) (x u c : ℤ) (both : Bool) : Prop :=
  ∃ (d : ℕ) (a b y : ℤ) (ψ φ : ℤ → ℂ) (L M T U ω : ℂ) (w : ℕ → ZMod 2),
    Odd d ∧ OddGauss.Character n ψ ∧ OddGauss.Character d φ ∧
    a.natAbs.Coprime n ∧ c.natAbs.Coprime n ∧ b.natAbs.Coprime d ∧
    y.natAbs.Coprime d ∧ IsSquare (y:ZMod d) ∧ ω^4 = -1 ∧ ω ≠ 0 ∧
    Row n ψ a c L T U ω (places m) w (bits m x u both) ∧
    Row d φ b y M T U ω (places m) (w+ref m both) (bits m x u both)

def LatticeInput : Prop :=
  ∀ P C : ℤ, Admissible P C → ∀ a m : ℕ, 3<m → Odd m →
    ∀ t : ℤ, B P C a + coeff C a * t ≡ 0 [ZMOD A P C (2^a*m)] →
    ∀ x u : ℤ, Odd x → ¬(m:ℤ) ∣ x → Odd u → u.natAbs.Coprime m →
      let both := decide (coeff C a % 4 = 3)
      FourSums (part P C (2^a*m)) m x u (eval t m both x u) both

theorem reciprocity (l : LatticeInput) : Reciprocity := by
  intro P C h a m big o t rt x u ox nx ou cu
  obtain ⟨d,a₁,b,y,ψ,φ,L,M,T,U,ω,w,od,add,ad,pa,pc,pb,py,sy,hw,nw,r,s⟩ :=
    l P C h a m big o t rt x u ox nx ou cu
  have z := PhaseComparison.compare (odd_part h a big o) od add ad pa pc pb py sy r s hw nw
  rw [recover big o nx ou cu] at z
  exact z

theorem target (l : LatticeInput) : Target :=
  ExplicitComparison.target (reciprocity l)

end FirstPrimes.LatticeBridge
