import FirstPrimes.TransferBits

/-! Direct proof of (4) by pairing the terms indexed by z and pz.
This avoids identifying the weighted sum with a separate unit sum. -/
namespace FirstPrimes.DirectMove
open FirstPrimes.SawMove FirstPrimes.TripleLift FirstPrimes.TransferBits
open FirstPrimes.ReducedOrder FirstPrimes.MobiusParity Finset

theorem sum_val (v : ℕ) [NeZero v] (f : ℕ → ℚ) :
    ∑ j : ZMod v, f j.val = ∑ j ∈ range v, f j := by
  refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt)
    (fun a _ b _ eq => ZMod.val_injective v eq) ?_ (by intros; rfl)
  intro i hi
  exact ⟨(i : ZMod v), mem_univ _, by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]⟩

private theorem blocks (f : ℕ → ℚ) (p v : ℕ) :
    ∑ j ∈ range (p*v), f j =
      ∑ i ∈ range v, ∑ r ∈ range p, f (r*v+i) := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp_rw [sum_range_succ (n := n)]
    rw [sum_add_distrib]

theorem lift (p v : ℕ) [Fact p.Prime] (hv : 0 < v)
    (c d : ℤ) (hc : (c : ZMod p) ≠ 0) :
    D (p*v) c (p*d) = p*D v c d := by
  have hp : 0 < (p:ℚ) := by exact_mod_cast NeZero.pos p
  have hvr : 0 < (v:ℚ) := by exact_mod_cast hv
  let F (i : ℕ) := A (c*(i/((p*v:ℕ):ℚ))) * A ((↑(p*d:ℤ):ℚ)*(i/((p*v:ℕ):ℚ)))
  have h (j : ℕ) : ∑ r ∈ range p, F (r*v+j) =
      A (c*(j/(v:ℚ))) * A (d*(j/(v:ℚ))) := by
    rw [← sum_val p (fun r => F (r*v+j))]
    have e := one_fiber p c d hc ((j:ℚ)/(p*v))
    rw [show (p:ℚ)*(j/(p*(v:ℚ))) = j/v by field_simp] at e
    refine Eq.trans ?_ e
    apply sum_congr rfl
    intro r _
    unfold F
    push_cast
    rw [show (r.val*v+(j:ℚ))/(p*v) = j/(p*v)+r.val/p by field_simp;ring]
  change (↑(p*v:ℕ):ℚ) * ∑ j ∈ range (p*v), F j = p*D v c d
  rw [blocks, Nat.cast_mul,mul_assoc]
  simp_rw [h]
  rfl

theorem zm (v : ℕ) [NeZero v] (a b : ℤ) :
    D v a b = v * ∑ i : ZMod v, A ((((a : ZMod v)*i).val : ℚ)/v) *
      A ((((b : ZMod v)*i).val : ℚ)/v) := by
  unfold D
  rw [← sum_val v]
  congr 1
  apply sum_congr rfl
  intro i _
  have h := recast v 0 a i
  have g := recast v 0 b i
  simp only [zero_add] at h g
  rw [h,g]

theorem scale (p v : ℕ) [NeZero v] (cop : p.Coprime v) (a b : ℤ) :
    D v (p*a) (p*b) = D v a b := by
  rw [zm,zm]
  congr 1
  refine Fintype.sum_equiv (Units.mulLeft (ZMod.unitOfCoprime p cop)) _ _ ?_
  intro x
  change _ = A ((((a : ZMod v)*((p : ZMod v)*x)).val : ℚ)/v) *
      A ((((b : ZMod v)*((p : ZMod v)*x)).val : ℚ)/v)
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm (p : ZMod v) (a:ZMod v),
    mul_comm (p : ZMod v) (b:ZMod v),mul_assoc,mul_assoc]

theorem symmetry (v : ℕ) (a b : ℤ) : D v a b = D v b a := by
  unfold D
  congr 1
  apply sum_congr rfl
  intro _ _
  exact mul_comm _ _

theorem cross (p v : ℕ) [Fact p.Prime] (hv : 0 < v) (cop : p.Coprime v)
    (c d t : ℤ) (hc : (c : ZMod p) ≠ 0) (hd : (d : ZMod p) ≠ 0)
    (ht : (p : ZMod v)*t = c) :
    D (p*v) c (p*d) = p * D v (p*t) d ∧ D (p*v) (p*t) d = p * D v c (p*d) := by
  letI : NeZero v := ⟨hv.ne'⟩
  have same (a : ℤ) : D v (p*t) a = D v c a := by
    rw [zm,zm,Int.cast_mul,Int.cast_natCast,ht]
  constructor
  · rw [lift p v hv c d hc,same]
  · rw [symmetry,lift p v hv d t hd,symmetry v d t,
      ← same,scale p v cop]

theorem cross_scaled (p v L : ℕ) [Fact p.Prime] (hv : 0 < v) (dv : v ∣ L)
    (cop : p.Coprime L) (odd : (2 : ZMod p) ≠ 0)
    (c d t : ℤ) (hc : (c : ZMod p) ≠ 0) (hd : (d : ZMod p) ≠ 0)
    (ht : (p : ZMod L)*t = c) :
    scaled (p*L) (p*v) c (p*d) = p * scaled (p*L) v (p*t) d ∧
    scaled (p*L) (p*v) (p*t) d = p * scaled (p*L) v c (p*d) := by
  have ht' : (p : ZMod v)*t = c := by
    rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_eq_intCast_iff]
    apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv)
    rwa [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast]
  obtain ⟨h1,h2⟩ := cross p v hv (cop.of_dvd_right dv) c d t hc hd ht'
  obtain ⟨g1,g2⟩ := cross p v hv (cop.of_dvd_right dv) c (2*d) t hc
    (by rw [Int.cast_mul,Int.cast_ofNat];exact mul_ne_zero odd hd) ht'
  unfold scaled
  rw [show 2*(p*d) = (p:ℤ)*(2*d) by ring, h1,h2,g1,g2]
  constructor <;> ring

private theorem exchange {ps : List ℤ} {p : ℤ} {f g : ℤ → ℤ}
    (h : OnCube (fun z => weighted g (p*z) = 1*weighted f z) ps 1)
    (h' : OnCube (fun z => weighted f (p*z) = 1*weighted g z) ps 1) :
    alt (p::ps) (weighted f) 1 = - alt (p::ps) (weighted g) 1 := by
  have x := linear h (show p*1 = p*1 by rfl)
  have y := linear h' (show p*1 = p*1 by rfl)
  change alt ps (weighted f) 1 - alt ps (weighted f) (p*1) =
    -(alt ps (weighted g) 1 - alt ps (weighted g) (p*1))
  rw [x,y]
  ring

/-- Move p to the other coordinate. Both half differences are computed
from D. Only their individual one-level parity formula is assumed. -/
theorem move (p L : ℕ) [Fact p.Prime] (cop : p.Coprime L)
    (c d t : ℤ) (hc : (c : ZMod p) ≠ 0) (hd : (d : ZMod p) ≠ 0)
    (ht : (p : ZMod L)*t = c) {ps : List ℕ} (l : Level (p*L) (p::ps))
    (hf : Leaf (p*L) c (p*d)) (hg : Leaf (p*L) (p*t) d) :
    j (p*L) (p::ps) c (p*d) = j (p*L) (p::ps) (p*t) d := by
  have pp := NeZero.pos p
  have pl := Nat.pos_of_mul_pos_left l.pos
  have odd : (2 : ZMod p) ≠ 0 := by
    have pr := (l.hp p (by simp)).1
    have po := (l.hp p (by simp)).2
    have e : ¬ p ∣ 2 := by
      rw [Nat.prime_dvd_prime_iff_eq pr Nat.prime_two]
      intro e
      subst p
      exact absurd po (by decide)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp e
  have eq := move_order (d := d) pp pl ((ZMod.isUnit_iff_coprime p L).mpr cop) ht
  have h1 := fits l hf (slope (p*L) (c*(p*d)).natAbs) (fun _ _ => rfl)
  have h2 := fits l hg (slope (p*L) (c*(p*d)).natAbs) (by simp only [slope,eq,implies_true])
  apply opposite h1 h2 l.len'
  have pd : (1:ℤ)*(primes ps).prod ∣ (L:ℤ) := by
    rw [one_mul,primes,← Nat.cast_list_prod,Int.natCast_dvd_natCast]
    exact Nat.dvd_of_mul_dvd_mul_left pp (by simpa only [List.prod_cons] using l.dvd)
  have pos : ∀ q ∈ primes ps, 0 < q := fun q hq => l.pos' q (List.mem_cons_of_mem _ hq)
  let f := dataAt (p*L) c (p*d)
  let g := dataAt (p*L) (p*t) d
  have pair (z : ℤ) (v : ℕ) (hv : 0 < v) (e : (L:ℤ) = z*v) :
      weighted g (p*z) = 1 * weighted f z ∧ weighted f (p*z) = 1 * weighted g z := by
    have dv : v ∣ L := Int.natCast_dvd_natCast.mp (e ▸ dvd_mul_left _ _)
    have ek : (↑(p*L:ℕ):ℤ) = z*(↑(p*v:ℕ):ℤ) := by push_cast; rw [e];ring
    have el : (↑(p*L:ℕ):ℤ) = (p*z)*v := by push_cast;rw [e];ring
    have up := mul_pos pp hv
    obtain ⟨a,b⟩ := cross_scaled p v L hv dv cop odd c d t hc hd ht
    rw [← values l.pos hf _ _ up ek,← values l.pos hg _ _ hv el] at a
    rw [← values l.pos hg _ _ up ek,← values l.pos hf _ _ hv el] at b
    have a' : f z = p*g (p*z) := by exact_mod_cast a
    have b' : g z = p*f (p*z) := by exact_mod_cast b
    unfold weighted
    rw [a',b']
    constructor <;> ring
  exact exchange (support pl pd (by decide) pos (fun z v hv e => (pair z v hv e).1))
    (support pl pd (by decide) pos (fun z v hv e => (pair z v hv e).2))

end FirstPrimes.DirectMove
