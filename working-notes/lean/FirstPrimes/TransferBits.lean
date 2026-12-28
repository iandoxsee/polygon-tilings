import FirstPrimes.TripleLift
import FirstPrimes.ReducedOrder

/-! The bridge from the single-level parity formula to the §5 transfers.
All arrays here are defined from the rational sawtooth, with an integer
floor that is exact on the relevant divisors under the Leaf hypothesis. -/
namespace FirstPrimes.TransferBits
open FirstPrimes.TripleLift FirstPrimes.ReducedOrder FirstPrimes.MobiusParity

def Leaf (k : ℕ) (c d : ℤ) : Prop :=
  ∀ v : ℕ, 0 < v → v ∣ k → ∃ t : ℤ,
    scaled k v c d = ((eps (R v (c*d).natAbs) + 2*t : ℤ) : ℚ)

def dataAt (k : ℕ) (c d z : ℤ) := ⌊scaled k (k/z.natAbs) c d⌋

def primes (ps : List ℕ) : List ℤ := ps.map Nat.cast

structure Level (k : ℕ) (ps : List ℕ) : Prop where
  pos : 0 < k
  odd : Odd k
  dvd : ps.prod ∣ k
  hp : ∀ p ∈ ps, p.Prime ∧ Odd p
  nd : ps.Nodup
  len : 2 ≤ ps.length

variable {k : ℕ} {ps : List ℕ} {c d : ℤ}

theorem Level.dvd' (l : Level k ps) : (primes ps).prod ∣ (k : ℤ) := by
  rw [primes, ← Nat.cast_list_prod]
  exact_mod_cast l.dvd

theorem Level.pos' (l : Level k ps) : ∀ p ∈ primes ps, 0 < p := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact_mod_cast (l.hp q hq).1.pos

theorem Level.len' (l : Level k ps) : 2 ≤ (primes ps).length := by
  simpa [primes] using l.len

theorem exact_leaf (hk : 0 < k) (h : Leaf k c d) (z : ℤ) (v : ℕ)
    (hv : 0 < v) (eq : (k : ℤ) = z*v) :
    (dataAt k c d z : ℚ) = scaled k v c d ∧
      2 ∣ dataAt k c d z - eps (R k (z.natAbs*(c*d).natAbs)) := by
  have e := congrArg Int.natAbs eq
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at e
  have hz : 0 < z.natAbs := Nat.pos_of_ne_zero (by intro hh;rw [hh,zero_mul] at e;omega)
  obtain ⟨t,ht⟩ := h v hv (e ▸ dvd_mul_left v z.natAbs)
  have div : k/z.natAbs = v := by rw [e,Nat.mul_div_cancel_left v hz]
  rw [dataAt,div,ht,Int.floor_intCast,reduce hz hv e]
  exact ⟨rfl,by omega⟩

theorem values (hk : 0 < k) (h : Leaf k c d) : Values k c d (dataAt k c d) :=
  fun z v hv eq => (exact_leaf hk h z v hv eq).1

theorem fits (l : Level k ps) (h : Leaf k c d) (a : ℤ → ℤ)
    (ha : ∀ p ∈ ps, a p = slope k (c*d).natAbs p) :
    Fits (dataAt k c d) a (primes ps) 1 (eps (R k (c*d).natAbs)) := by
  refine affine (m := (c*d).natAbs) l.pos l.odd l.hp l.nd ?_ ?_ ?_
  · simpa using ha
  · simp
  · apply support l.pos (by simpa using l.dvd') (by decide) l.pos'
    exact fun z v hv eq => (exact_leaf l.pos h z v hv eq).2

def j (k : ℕ) (ps : List ℕ) (c d : ℤ) := bit (primes ps) (dataAt k c d)
def w (k : ℕ) (ps : List ℕ) (c d : ℤ) := bit (primes ps) (weighted (dataAt k c d))

theorem integral (l : Level k ps) (h : Leaf k c d) :
    2 ∣ alt (primes ps) (dataAt k c d) 1 ∧ 2 ∣ alt (primes ps) (weighted (dataAt k c d)) 1 := by
  have hf := fits l h (slope k (c*d).natAbs) (fun _ _ => rfl)
  exact ⟨(compare hf (by decide) l.len').1, MobiusParity.integral hf l.len'⟩

theorem adjoined (l : Level k ps) (no : ¬ 3 ∣ k) (hc : (c : ZMod 3) ≠ 0)
    (h1 : Leaf k c 1) (h3 : Leaf k c 3) (ht : Leaf (3*k) c 3) :
    j (3*k) (3::ps) c 3 = w k ps c 1 + w k ps c 3 := by
  have hf := fits l h1 (slope k c.natAbs) (by simp)
  have hg := fits l h3 (slope k c.natAbs) (by
    intro p hp
    rw [mul_comm c (3:ℤ),Int.natAbs_mul,show (3:ℤ).natAbs = 3 by rfl]
    exact (same_three l.pos (Or.inl no) p (l.hp p hp).1).symm)
  exact adjoined_bit l.pos l.dvd' l.pos' l.len' hc (values l.pos h1) (values l.pos h3)
    (values (by have := l.pos;omega) ht) hf hg

theorem paired (l : Level k ps) (upper : Level (3*k) ps) (three : 3 ∣ k)
    (hc : (c : ZMod 3) ≠ 0)
    (h1 : Leaf (3*k) c 1) (h3 : Leaf (3*k) c 3) (hl : Leaf k c 1) :
    j (3*k) ps c 1 + j k ps c 1 = w (3*k) ps c 1 + w (3*k) ps c 3 := by
  have no : ¬ 3 ∣ c.natAbs := by
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hc
  have nine : 9 ∣ 3*k := Nat.mul_dvd_mul_left 3 three
  have hf := fits upper h1 (slope (3*k) c.natAbs) (by simp)
  have hg := fits upper h3 (slope (3*k) c.natAbs) (by
    intro p hp
    rw [mul_comm c (3:ℤ),Int.natAbs_mul,show (3:ℤ).natAbs = 3 by rfl]
    exact (same_three upper.pos (Or.inr ⟨nine,no⟩) p (upper.hp p hp).1).symm)
  exact paired_bit l.pos l.dvd' l.pos' l.len' hc (values upper.pos h3) (values l.pos hl) hf hg

/-- Identification of the weighted divisor sum with the CRT unit sum.
This is an input, separate from the signed equality proved in SawMove. -/
def Identifies (p L : ℕ) [NeZero p] [NeZero L] (ps : List ℕ) (c d : ℤ) :=
  (alt (primes ps) (weighted (dataAt (p*L) c d)) 1 : ℚ) = 2*p*L*SawMove.B p L c d

theorem move (p L : ℕ) [Fact p.Prime] [NeZero L] (u : (ZMod L)ˣ)
    (hu : (u : ZMod L) = p) (t : ℤ) (hc : (c : ZMod p) ≠ 0)
    (hd : (d : ZMod p) ≠ 0) (ht : (p : ZMod L)*t = c) (odd : (2 : ZMod p) ≠ 0)
    (l : Level (p*L) ps) (h1 : Leaf (p*L) c (p*d)) (h2 : Leaf (p*L) (p*t) d)
    (left : Identifies p L ps c (p*d)) (right : Identifies p L ps (p*t) d) :
    j (p*L) ps c (p*d) = j (p*L) ps (p*t) d := by
  have eq := move_order (d := d) (NeZero.pos p) (NeZero.pos L) (hu ▸ u.isUnit) ht
  have hf := fits l h1 (slope (p*L) (c*(p*d)).natAbs) (fun _ _ => rfl)
  have hg := fits l h2 (slope (p*L) (c*(p*d)).natAbs) (by simp only [slope,eq,implies_true])
  exact move_bit hf hg l.len' p L u hu c d t hc hd ht odd left right

end FirstPrimes.TransferBits
