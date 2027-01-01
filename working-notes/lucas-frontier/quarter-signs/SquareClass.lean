import LucasDiscriminant
import LucasLift

/-! A square-class reduction for the fixed-index part of the Lucas problem.
    The last theorem assumes the divisor-product identity for a family
    of integral factors. It derives the necessary square class without
    any hypothesis about the order of primes in those factors. -/

open LayerPrimitive
namespace LucasSquareClass

def SquareFree (a : Nat) : Prop := ∀ p, Prime p → ¬ p^2 ∣ a

variable {a b p q n : Nat}

theorem squareFree_mul (hp : Prime p) (hs : SquareFree a) (hf : ¬ p ∣ a) :
    SquareFree (p * a) := by
  intro q hq h
  by_cases he : q = p
  · subst q
    rw [Nat.pow_two, Nat.mul_dvd_mul_iff_left (by have := hp.1; omega)] at h
    exact hf h
  have no : ¬ q ∣ p := fun d => he ((hp.2 q d).resolve_left (Nat.ne_of_gt hq.1))
  exact hs q hq ((hq.cancel no 2).mp h)

theorem odd_dvd (h : OddAt p b) : p ∣ b := by
  obtain ⟨r,t,rfl,_⟩ := h
  rw [Nat.pow_succ]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _

theorem odd_mul (hp : Prime p) (h : OddAt p b) (ha : ¬ p ∣ a) :
    OddAt p (a*b) := by
  obtain ⟨r,t,rfl,ht⟩ := h
  exact ⟨r,a*t,by ac_rfl,fun d => ht ((hp.split d).resolve_left ha)⟩

/-- If all the odd valuations of b are supported on n, its square-free
part divides n, with no multiplicities of n needed. -/
theorem square_class (supported : ∀ p, Prime p → OddAt p b → p ∣ n) :
    ∃ a y : Nat, a ∣ n ∧ SquareFree a ∧ b = a * y^2 := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases hs : Square b
    · obtain ⟨y,rfl⟩ := hs
      refine ⟨1, y, Nat.one_dvd n, ?_, by rw [Nat.one_mul, Nat.pow_two]⟩
      intro q hq h
      have d : q ∣ 1 := Nat.dvd_trans
        (show q ∣ q^2 by rw [Nat.pow_two]; exact Nat.dvd_mul_left _ _) h
      exact (Nat.ne_of_gt hq.1) (Nat.eq_one_of_dvd_one d)
    obtain ⟨p,hp,h⟩ := nonsquare_odd hs
    have pn := supported p hp h
    obtain ⟨r,t,he,ht⟩ := h
    have tp : 0 < t := Nat.pos_of_ne_zero (fun ht0 => ht (by rw [ht0]; simp))
    have lt : t < b := by
      have pp := hp.1
      have po : 0 < p^(2*r) := Nat.pow_pos (by omega)
      have big := Nat.mul_le_mul_right p (show 1 ≤ p^(2*r) by omega)
      rw [Nat.one_mul] at big
      rw [he,Nat.pow_succ]
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right
        (show 1 < p^(2*r)*p by omega) tp
    have sub : ∀ q, Prime q → OddAt q t → q ∣ n := by
      intro q hq ho
      have free : ¬ q ∣ p := by
        intro hd
        have eq := (hp.2 q hd).resolve_left (Nat.ne_of_gt hq.1)
        exact ht (eq ▸ odd_dvd ho)
      apply supported q hq
      rw [he]
      exact odd_mul hq ho (hq.powfree free _)
    obtain ⟨a,y,an,sa,ay⟩ := ih t lt sub
    have pa : ¬ p ∣ a := fun h => ht (by rw [ay]; exact Nat.dvd_mul_right_of_dvd h _)
    refine ⟨p*a,p^r*y,?_,squareFree_mul hp sa pa,?_⟩
    · obtain ⟨c,hc⟩ := an
      rw [hc] at pn ⊢
      rw [Nat.mul_comm p]
      exact Nat.mul_dvd_mul_left a ((hp.split pn).resolve_left pa)
    rw [he,ay,Nat.pow_succ,Nat.pow_mul,Nat.pow_two]
    rw [show (p*p)^r = p^r*p^r by rw [Nat.mul_pow], Nat.pow_two, Nat.pow_two]
    ac_rfl

/-- Pure integer divisibilities for the cofactor of the last layer.
    For a homogeneous cyclotomic factor A, every proper layer appears at
    least once in the product of the U_(n/q) for primes q dividing n.
    Those terms all divide C individually. -/
structure Layer (P Q : Int) (n : Nat) (A C : Int) : Prop where
  factor : U P Q n = A * C
  lower : ∀ q : Nat, Prime q → q ∣ n → U P Q (n/q) ∣ C
  upper : C.natAbs ∣ cuts P Q n (factors n)

variable {P Q A C : Int}

theorem off_cuts (cp : LucasDiscriminant.Coprime P Q)
    (pos : 0 < n) (nonzero : U P Q n ≠ 0)
    (layer : Layer P Q n A C) (hp : Prime p) (hit : p ∣ A.natAbs) (off : ¬ p ∣ n) :
    ¬ p ∣ cuts P Q n (factors n) := by
  have full : (p:Int) ∣ U P Q n := by
    rw [layer.factor]
    exact Int.dvd_trans (cast_dvd.mp hit) (Int.dvd_mul_right _ _)
  have hd := LucasDiscriminant.away hp cp pos off full
  refine (cleanCuts hp _).mpr ⟨hd,?_⟩
  intro q hq old
  obtain ⟨prime,qn⟩ := (factors_complete pos q).mp hq
  have pq : ¬ p ∣ q := fun d => off (Nat.dvd_trans d qn)
  obtain ⟨l,hl,free⟩ := LucasLift.lift hp (adj hp hd) old pq
  rw [Nat.div_mul_cancel qn] at hl
  obtain ⟨u,hu⟩ := layer.lower q prime qn
  have dpos : 0 < (U P Q (n/q)).natAbs := by
    apply Int.natAbs_pos.mpr
    intro z
    apply nonzero
    rw [layer.factor,hu,z,Int.zero_mul,Int.mul_zero]
  have eq : l = A.natAbs*u.natAbs := by
    apply Nat.eq_of_mul_eq_mul_left dpos
    rw [← hl,layer.factor,hu,Int.natAbs_mul,Int.natAbs_mul]
    ac_rfl
  exact free (eq.symm ▸ Nat.dvd_mul_right_of_dvd hit _)

theorem failure_supported (cp : LucasDiscriminant.Coprime P Q)
    (pos : 0 < n) (nonzero : U P Q n ≠ 0)
    (layer : Layer P Q n A C) (fail : ¬ HasWitness P Q n) :
    ∀ p, Prime p → OddAt p A.natAbs → p ∣ n := by
  intro p hp odd
  apply Classical.byContradiction
  intro off
  have clean := off_cuts cp pos nonzero layer hp (odd_dvd odd) off
  have free : ¬ p ∣ C.natAbs := fun h => clean (Nat.dvd_trans h layer.upper)
  have full : OddAt p (U P Q n).natAbs := by
    rw [layer.factor, Int.natAbs_mul, Nat.mul_comm]
    exact odd_mul hp odd free
  obtain ⟨hd,first⟩ := (avoid pos hp (cast_dvd.mp (odd_dvd full))
    (factors_complete pos)).mp clean
  obtain ⟨r, divides, stops⟩ := full.exact hp
  exact fail ⟨p,r,hp,hd,first,intpow.mp divides,fun h => stops (intpow.mpr h)⟩

theorem failure_twist (cp : LucasDiscriminant.Coprime P Q)
    (pos : 0 < n) (nonzero : U P Q n ≠ 0)
    (layer : Layer P Q n A C) (fail : ¬ HasWitness P Q n) :
    ∃ a : Int, ∃ y : Nat, a.natAbs ∣ n ∧ SquareFree a.natAbs ∧ A = a*(y:Int)^2 := by
  obtain ⟨d,y,dn,sd,eq⟩ := square_class (failure_supported cp pos nonzero layer fail)
  have cast : (A.natAbs:Int) = (d:Int)*(y:Int)^2 := by
    rw [eq, Int.natCast_mul, Int.natCast_pow]
  by_cases h : 0 ≤ A
  · exact ⟨d,y,by simpa using dn,by simpa using sd, by omega⟩
  exact ⟨-(d:Int),y,by simpa using dn,by simpa using sd, by rw [Int.neg_mul]; omega⟩

/-- An indexed product over the positive divisors. -/
def divisors (j : Nat) : List Nat :=
  (List.range (j+1)).filter (fun d => decide (0 < d ∧ d ∣ j))

def product (L : Nat → Int) : List Nat → Nat
  | [] => 1
  | d :: ds => (L d).natAbs * product L ds

/-- This is the remaining cyclotomic identity. Take L(1)=1, L(2)=P,
    and L(d) the homogeneous final factor for d>2. -/
def Factorization (P Q : Int) (L : Nat → Int) : Prop :=
  ∀ j : Nat, 0 < j → (U P Q j).natAbs = product L (divisors j)

variable {L : Nat → Int} {d : Nat} {ds es : List Nat}

theorem mem_divisors (hn : 0 < n) : d ∈ divisors n ↔ 0 < d ∧ d ∣ n := by
  simp only [divisors,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h.2),h⟩⟩

theorem nodup_divisors (j : Nat) : (divisors j).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem product_append (ds es : List Nat) :
    product L (ds ++ es) = product L ds * product L es := by
  induction ds with
  | nil => simp [product]
  | cons x ds ih => simp [product, ih, Nat.mul_assoc]

theorem product_erase (hd : d ∈ ds) :
    product L ds = (L d).natAbs * product L (ds.erase d) := by
  induction ds with
  | nil => simp at hd
  | cons x xs ih =>
    by_cases h : x = d
    · subst x
      rw [List.erase_cons_head,product]
    rw [List.erase_cons_tail (by simpa using h),product,product,
      ih ((List.mem_cons.mp hd).resolve_left (Ne.symm h)),Nat.mul_left_comm]

theorem product_dvd (nd : ds.Nodup) (sub : ∀ d ∈ ds, d ∈ es) :
    product L ds ∣ product L es := by
  induction ds generalizing es with
  | nil => simp [product]
  | cons x xs ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [product,product_erase (sub x (by simp))]
    apply Nat.mul_dvd_mul_left
    apply ih tail
    intro d hd
    have ne : d ≠ x := fun h => no (h ▸ hd)
    exact (List.mem_erase_of_ne ne).mpr (sub d (by simp [hd]))

theorem proper_lower (hn : 0 < n) (hq : Prime q) (qn : q ∣ n) :
    product L (divisors (n/q)) ∣ product L ((divisors n).erase n) := by
  have pos := Nat.div_pos (Nat.le_of_dvd hn qn) (by have := hq.1; omega)
  apply product_dvd (nodup_divisors _)
  intro d hd
  obtain ⟨dp,dq⟩ := (mem_divisors pos).mp hd
  have lt := Nat.lt_of_le_of_lt (Nat.le_of_dvd pos dq) (Nat.div_lt_self hn hq.1)
  exact (nodup_divisors n).mem_erase_iff.mpr
    ⟨Nat.ne_of_lt lt, (mem_divisors hn).mpr ⟨dp,Nat.dvd_trans dq (Nat.div_dvd_of_dvd qn)⟩⟩

theorem proper_upper (hn : 0 < n) :
    product L ((divisors n).erase n) ∣
      product L ((factors n).flatMap fun q => divisors (n/q)) := by
  apply product_dvd ((nodup_divisors n).erase _)
  intro d hd
  obtain ⟨ne,inD⟩ := (nodup_divisors n).mem_erase_iff.mp hd
  obtain ⟨dp,t,dt⟩ := (mem_divisors hn).mp inD
  have big : 1 < t := by
    have t0 : t ≠ 0 := fun h => by rw [h,Nat.mul_zero] at dt; omega
    have t1 : t ≠ 1 := fun h => by rw [h,Nat.mul_one] at dt; omega
    omega
  obtain ⟨q,hq,div⟩ := prime_factor big
  have qd : q*d ∣ n := by rw [dt,Nat.mul_comm q]; exact Nat.mul_dvd_mul_left _ div
  have qn := Nat.dvd_trans (Nat.dvd_mul_right q d) qd
  have pos := Nat.div_pos (Nat.le_of_dvd hn qn) (by have := hq.1; omega)
  exact List.mem_flatMap.mpr ⟨q,(factors_complete hn q).mpr ⟨hq,qn⟩,
    (mem_divisors pos).mpr ⟨dp,Nat.dvd_div_of_mul_dvd qd⟩⟩

theorem into_cuts (fac : Factorization P Q L) (hn : 0 < n)
    (div : ∀ q ∈ ds, q ∣ n) :
    product L (ds.flatMap fun q => divisors (n/q)) ∣ cuts P Q n ds := by
  induction ds with
  | nil => simp [product]
  | cons q ds ih =>
    have qn := div q (by simp)
    have pos := Nat.div_pos (Nat.le_of_dvd hn qn) (Nat.pos_of_dvd_of_pos qn hn)
    rw [List.flatMap_cons,product_append,cuts,fac _ pos]
    exact Nat.mul_dvd_mul_left _ (ih (fun i hi => div i (by simp [hi])))

theorem layer_of_factorization (fac : Factorization P Q L)
    (hn : 0 < n) (nonzero : U P Q n ≠ 0) : ∃ C, Layer P Q n (L n) C := by
  have eq := fac n hn
  rw [product_erase ((mem_divisors hn).mpr ⟨hn,Nat.dvd_refl _⟩)] at eq
  obtain ⟨C,hC⟩ := Int.natAbs_dvd_natAbs.mp
    (show (L n).natAbs ∣ (U P Q n).natAbs by rw [eq]; exact Nat.dvd_mul_right _ _)
  have pos : 0 < (L n).natAbs := by
    apply Int.natAbs_pos.mpr
    exact fun h => nonzero (by rw [hC,h,Int.zero_mul])
  rw [hC,Int.natAbs_mul] at eq
  have ce := Nat.eq_of_mul_eq_mul_left pos eq
  refine ⟨C,hC,?_,?_⟩
  · intro q hq qn
    apply Int.natAbs_dvd_natAbs.mp
    rw [ce, fac _ (Nat.div_pos (Nat.le_of_dvd hn qn) (by have := hq.1; omega))]
    exact proper_lower hn hq qn
  rw [ce]
  exact Nat.dvd_trans (proper_upper hn)
    (into_cuts fac hn (fun q hq => ((factors_complete hn q).mp hq).2))

theorem twist_of_factorization (fac : Factorization P Q L)
    (cp : LucasDiscriminant.Coprime P Q) (hn : 0 < n)
    (nonzero : U P Q n ≠ 0) (fail : ¬ HasWitness P Q n) :
    ∃ a : Int, ∃ y : Nat, a.natAbs ∣ n ∧ SquareFree a.natAbs ∧ L n = a*(y:Int)^2 := by
  obtain ⟨C,hC⟩ := layer_of_factorization fac hn nonzero
  exact failure_twist cp hn nonzero hC fail

#print axioms square_class
#print axioms off_cuts
#print axioms failure_twist
#print axioms twist_of_factorization
end LucasSquareClass
