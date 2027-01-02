import Audit27
import OldBound

namespace Granville.Audit28
open LayerPrimitive ExceptionAudit Finset OldBound Audit27

variable {P Q : ℤ} {n p q : ℕ} {f : ℕ → ℕ}

def ds (n : ℕ) := (n.divisors.erase 1).erase n

def Layers (P Q : ℤ) (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → (U P Q n).natAbs = ∏ d ∈ n.divisors.erase 1, f d

theorem sub_top (hn : 0<n) (hq : LayerPrimitive.Prime q) (qn : q ∣ n) :
    (n/q).divisors.erase 1 ⊆ ds n := by
  intro d hd
  obtain ⟨ne,hd⟩ := mem_erase.mp hd
  have posq := Nat.div_pos (Nat.le_of_dvd hn qn) (by have := hq.1;omega)
  have lt := lt_of_le_of_lt (Nat.le_of_dvd posq (Nat.mem_divisors.mp hd).1)
    (Nat.div_lt_self hn hq.1)
  exact mem_erase.mpr ⟨lt.ne,mem_erase.mpr ⟨ne,
    Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd qn) hd⟩⟩

theorem above_d {d : ℕ} (hn : 0<n) (hd : d ∈ ds n) :
    ∃ q, LayerPrimitive.Prime q ∧ q ∣ n ∧ d ∈ (n/q).divisors.erase 1 := by
  obtain ⟨ne,hd⟩ := mem_erase.mp hd
  obtain ⟨no,hd⟩ := mem_erase.mp hd
  obtain ⟨k,he⟩ := (Nat.mem_divisors.mp hd).1
  have big : 1 < k := by
    by_contra! le
    interval_cases k <;> simp_all
  obtain ⟨q,pr,dvd⟩ := prime_factor big
  have qn : q ∣ n := by rw [he];exact dvd_mul_of_dvd_right dvd _
  have pos := Nat.div_pos (Nat.le_of_dvd hn qn) (by have := pr.1;omega)
  refine ⟨q,pr,qn,mem_erase.mpr ⟨no,Nat.mem_divisors.mpr ⟨?_,pos.ne'⟩⟩⟩
  rw [Nat.dvd_div_iff_mul_dvd qn, mul_comm q, he]
  exact Nat.mul_dvd_mul_left _ dvd

lemma old_last (hn : 0<n) : last P Q n * old P Q n (factors n) = (U P Q n).natAbs :=
  Nat.div_mul_cancel (old_dvd (fun q h => ((factors_complete hn q).mp h).2)).1

lemma unique_face (hp : Admissible P Q) (hn : 0<n) (pr : LayerPrimitive.Prime p)
    (hit : p ∣ last P Q n) (qr : LayerPrimitive.Prime q) (qn : q ∣ n)
    (prev : p ∣ (U P Q (n/q)).natAbs) : p=q := by
  by_contra ne
  obtain ⟨k,e,no⟩ := LucasLift.lift pr
    (LucasDiscriminant.consecutive pr (admissibleCp hp)) (cast_dvd.mp prev)
    (LucasTwist.distinct pr qr ne)
  obtain ⟨t,et⟩ := mem_old (P:=P) (Q:=Q) ((factors_complete hn q).mpr ⟨qr,qn⟩)
  rw [Nat.div_mul_cancel qn,← old_last hn,et,mul_left_comm] at e
  have pos := Nat.div_pos (Nat.le_of_dvd hn qn) (by have := qr.1;omega)
  have eq := Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr (hp.2.2.2.2 _ pos)) e
  exact no (eq ▸ dvd_mul_of_dvd_left hit t)

lemma proper_hit (hp : Admissible P Q) (hn : 0<n) (hf : Layers P Q f)
    (pr : LayerPrimitive.Prime p) (hit : p ∣ last P Q n)
    {d : ℕ} (hd : d ∈ ds n) (ph : p ∣ f d) :
    p ∣ n ∧ d ∈ (n/p).divisors.erase 1 := by
  obtain ⟨q,qr,qn,mem⟩ := above_d hn hd
  have prev : p ∣ (U P Q (n/q)).natAbs := by
    rw [hf _ (Nat.div_pos (Nat.le_of_dvd hn qn) (by have := qr.1;omega))]
    exact dvd_trans ph (dvd_prod_of_mem f mem)
  cases unique_face hp hn pr hit qr qn prev
  exact ⟨qn,mem⟩

/-- The lcm of old terms equals the product over proper layers. -/
theorem exact_old (hp : Admissible P Q) (hn : 0<n) (hf : Layers P Q f) :
    old P Q n (factors n) = ∏ d ∈ ds n, f d := by
  refine le_antisymm (old_le_prod hp hn f hf) ?_
  have op : 0 < old P Q n (factors n) := Nat.pos_of_dvd_of_pos
    (old_dvd (fun q h => ((factors_complete hn q).mp h).2)).1
    (Int.natAbs_pos.mpr (hp.2.2.2.2 _ hn))
  apply Nat.le_of_dvd op
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k pr hd
  have r : LayerPrimitive.Prime p := Nat.prime_def.mp pr
  by_cases hit : p ∣ last P Q n
  · by_cases kz : k=0
    · simp [kz]
    have all := (pr.prime.dvd_finsetProd_iff f).mp
      (dvd_trans (dvd_pow_self p kz) hd)
    obtain ⟨d,hm,h⟩ := all
    have pn := (proper_hit hp hn hf r hit hm h).1
    refine dvd_trans ?_ (mem_old ((factors_complete hn p).mpr ⟨r,pn⟩))
    rw [hf _ (Nat.div_pos (Nat.le_of_dvd hn pn) pr.pos)]
    rw [← prod_sdiff (sub_top hn r pn)] at hd
    have free : ¬ p ∣ ∏ i ∈ ds n \ (n/p).divisors.erase 1, f i := by
      intro bad
      obtain ⟨i,mem,x⟩ := (pr.prime.dvd_finsetProd_iff f).mp bad
      obtain ⟨hi,no⟩ := mem_sdiff.mp mem
      exact no (proper_hit hp hn hf r hit hi x).2
    exact (r.cancel free k).mp hd
  apply (r.cancel hit k).mp
  rw [old_last hn,hf n hn]
  exact dvd_trans hd (prod_dvd_prod_of_subset _ _ f (erase_subset _ _))

theorem exact_last (hp : Admissible P Q) (hn : 1<n) (hf : Layers P Q f) :
    last P Q n = f n := by
  have pos : 0<n := by omega
  have op : 0 < old P Q n (factors n) := Nat.pos_of_dvd_of_pos
    (old_dvd (fun q h => ((factors_complete pos q).mp h).2)).1
    (Int.natAbs_pos.mpr (hp.2.2.2.2 _ pos))
  apply Nat.eq_of_mul_eq_mul_right op
  rw [old_last pos,hf n pos,exact_old hp pos hf]
  exact (mul_prod_erase _ _ (mem_erase.mpr ⟨hn.ne',Nat.mem_divisors.mpr ⟨dvd_refl n,pos.ne'⟩⟩)).symm

/-- Equality between the actual lcm quotient and the cyclotomic layer. -/
theorem exact_piece (hp : Admissible P Q) (hn : 1<n) (a b : ℂ)
    (hs : (P:ℂ) = a+b) (hq : (Q:ℂ) = a*b) :
    (last P Q n : ℝ) = ‖piece a b n‖ := by
  choose! k hk using (fun n => piece_int (n:=n) hp hs hq)
  have hf : Layers P Q (fun d => (k d).natAbs) := by
    intro j hj
    apply Nat.cast_injective (R:=ℝ)
    rw [← norm_int,sum_piece hp hj hs hq,norm_prod,Nat.cast_prod]
    apply prod_congr rfl
    intro d hd
    obtain ⟨ne,hd⟩ := mem_erase.mp hd
    have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hj
    rw [← hk d (by omega),norm_int]
  rw [exact_last hp hn hf,← hk n hn,norm_int]

#print axioms exact_piece


/-- Primitive part, stripped of index primes only. -/
def payload (P Q : ℤ) (n : ℕ) := clean n (last P Q n)

lemma payload_div (hn : 0 < n) : payload P Q n ∣ (U P Q n).natAbs := by
  rw [← old_last hn]
  apply dvd_mul_of_dvd_left
  exact ⟨_,(Audit27.split n _).trans (mul_comm _ _)⟩

lemma prime_profile (hp : Admissible P Q) (hn : 12<n)
    (pr : LayerPrimitive.Prime p) (hit : p ∣ payload P Q n) :
    (∀ k, p^k ∣ payload P Q n ↔ p^k ∣ (U P Q n).natAbs) ∧
    (∀ j, (p:ℤ) ∣ U P Q j ↔ n ∣ j) ∧ (n ∣ p-1 ∨ n ∣ p+1) := by
  have pos : 0<n := by omega
  have nz := hp.2.2.2.2 n pos
  obtain ⟨A,C,la,e⟩ := actual P Q pos nz
  have ph : (p:ℤ) ∣ U P Q n := cast_dvd.mp (dvd_trans hit (payload_div pos))
  have ht : p ∣ clean n A.natAbs := by rw [e];exact hit
  have off := clean_off hp hn la pr ht
  have hl : p ∣ A.natAbs := dvd_trans ht ⟨_,(Audit27.split n _).trans (mul_comm _ _)⟩
  have free := LucasSquareClass.off_cuts (admissibleCp hp) pos nz la pr hl off
  obtain ⟨un,first⟩ := (avoid pos pr ph (factors_complete pos)).mp free
  have law := rankLaw pr un pos ph first
  have bound := LucasRank.rank_bound pr un pos ph first
  refine ⟨?_,law,rankNeighbor pos (Nat.prime_def.mpr pr) (by omega) un law⟩
  have no : ¬p ∣ Nat.gcd n A.natAbs := fun h => off (dvd_trans h (Nat.gcd_dvd_left _ _))
  intro k
  rw [intpow,(to_layer pos la pr un first ph).2,payload,← e]
  conv_lhs => rw [← pr.cancel no,← Audit27.split]

lemma neighbor_mul {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (ex : n ∣ x-1 ∨ n ∣ x+1) (ey : n ∣ y-1 ∨ n ∣ y+1) :
    n ∣ x*y-1 ∨ n ∣ x*y+1 := by
  have one (d : ℕ) (pd : 0 < d) : n ∣ d-1 ↔ (d : ZMod n) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub pd, Nat.cast_one, sub_eq_zero]
  have neg (d : ℕ) : n ∣ d+1 ↔ (d : ZMod n) = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, eq_neg_iff_add_eq_zero]
  rw [one _ hx,neg] at ex
  rw [one _ hy,neg] at ey
  rw [one _ (Nat.mul_pos hx hy),neg,Nat.cast_mul]
  rcases ex with a|a <;> rcases ey with b|b <;> simp [a,b]

lemma divisor_neighbor (hp : Admissible P Q) (hn : 12<n)
    {d : ℕ} (dv : d ∣ payload P Q n) : n ∣ d-1 ∨ n ∣ d+1 := by
  have pos : 0<d := Nat.pos_of_dvd_of_pos (dvd_trans dv (payload_div (by omega)))
    (Int.natAbs_pos.mpr (hp.2.2.2.2 _ (by omega)))
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases l : 1<d
    · obtain ⟨p,r,pd⟩ := prime_factor l
      have ph := (prime_profile hp hn r (dvd_trans pd dv)).2.2
      obtain ⟨k,rfl⟩ := pd
      have pk : 0 < k := Nat.pos_of_dvd_of_pos (dvd_mul_left k p) pos
      have lk : k < p*k := by
        simpa using Nat.mul_lt_mul_of_pos_right r.1 pk
      exact neighbor_mul (lt_trans Nat.zero_lt_one r.1) pk ph
        (ih k lk (dvd_trans (dvd_mul_left k p) dv) pk)
    left
    simp [show d=1 by omega]

lemma exact_return (hp : Admissible P Q) (hn : 12<n) (pr : LayerPrimitive.Prime p)
    (ph : p ∣ payload P Q n) {j : ℕ} (nj : n ∣ j) (no : ¬p ∣ j) (k : ℕ) :
    p^k ∣ payload P Q n ↔ p^k ∣ (U P Q j).natAbs := by
  obtain ⟨t,rfl⟩ := nj
  have free : ¬p ∣ t := fun h => no (dvd_mul_of_dvd_right h _)
  obtain ⟨same,law,_⟩ := prime_profile hp hn pr ph
  obtain ⟨w,eq,off⟩ := LucasLift.lift pr
    (LucasDiscriminant.consecutive pr (admissibleCp hp)) ((law n).mpr (dvd_refl _)) free
  rw [eq,mul_comm,pr.cancel off,same]


/-- Cassini packages both possible neighboring indices without sign choices. -/
def defect (P Q : ℤ) (d : ℕ) := (U P Q d ^ 2 - Q^(d-1)).natAbs

private lemma cassini (P Q : ℤ) (j : ℕ) :
    U P Q (j+1)^2 - U P Q j * U P Q (j+2) = Q^j := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    rw [pow_succ Q,← ih,recU (j+1),recU j]
    ring

lemma defect_neighbor (P Q : ℤ) {d : ℕ} (hd : 0<d) :
    defect P Q d = (U P Q (d-1)).natAbs * (U P Q (d+1)).natAbs := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [defect,show j.succ-1 = j by omega,← cassini P Q j, sub_sub_cancel, Int.natAbs_mul]

/-- Every divisor of the primitive part has the *whole* primitive part as a
    divisor of its self-indexed defect. -/
theorem defect_dvd (hp : Admissible P Q) (hn : 12<n)
    {d : ℕ} (dv : d ∣ payload P Q n) : payload P Q n ∣ defect P Q d := by
  have pos : 0<d := Nat.pos_of_dvd_of_pos (dvd_trans dv (payload_div (by omega)))
    (Int.natAbs_pos.mpr (hp.2.2.2.2 _ (by omega)))
  have mul {j : ℕ} (h : n ∣ j) : payload P Q n ∣ (U P Q j).natAbs := by
    obtain ⟨k,rfl⟩ := h
    obtain ⟨l,_,_,hl,_⟩ := LucasLift.linear P Q n k
    exact dvd_trans (payload_div (by omega)) (Int.natAbs_dvd_natAbs.mpr ⟨l,hl⟩)
  rw [defect_neighbor P Q pos]
  exact (divisor_neighbor hp hn dv).elim
    (fun h => dvd_mul_of_dvd_left (mul h) _) (fun h => dvd_mul_of_dvd_right (mul h) _)

/-- On each prime of that divisor, the self-indexed defect has *exactly*
    the valuation of the original layer. -/
theorem defect_exact (hp : Admissible P Q) (hn : 12<n)
    {d : ℕ} (dv : d ∣ payload P Q n)
    (pr : LayerPrimitive.Prime p) (pd : p ∣ d) (k : ℕ) :
    p^k ∣ payload P Q n ↔ p^k ∣ defect P Q d := by
  have pos : 0<d := Nat.pos_of_dvd_of_pos (dvd_trans dv (payload_div (by omega)))
    (Int.natAbs_pos.mpr (hp.2.2.2.2 _ (by omega)))
  have hit := dvd_trans pd dv
  have left : ¬p ∣ d-1 := by
    intro bad
    have := Nat.eq_one_of_dvd_one (show p ∣ 1 from
      (by simpa [Nat.sub_sub_self pos] using Nat.dvd_sub pd bad))
    exact pr.1.ne' this
  have right : ¬p ∣ d+1 := fun h =>
    pr.1.ne' (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right pd).mp h))
  have law := (prime_profile hp hn pr hit).2.1
  have no (a : n ∣ d-1) (b : n ∣ d+1) : False := by
    have e : n ∣ 2 := by
      rw [show 2 = (d+1)-(d-1) by omega]
      exact Nat.dvd_sub b a
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) e
  rw [defect_neighbor P Q pos]
  rcases divisor_neighbor hp hn dv with a|b
  · have free : ¬p ∣ (U P Q (d+1)).natAbs := fun h =>
      no a ((law _).mp (cast_dvd.mp h))
    rw [mul_comm,pr.cancel free]
    exact exact_return hp hn pr hit a left k
  have free : ¬p ∣ (U P Q (d-1)).natAbs := fun h =>
    no ((law _).mp (cast_dvd.mp h)) b
  rw [pr.cancel free]
  exact exact_return hp hn pr hit b right k

/-- The self-indexed defect has a primitive odd valuation exactly when U_n does. -/
theorem defect_iff (hp : Admissible P Q) (hn : 12<n) :
    HasWitness P Q n ↔ ∃ p : ℕ, LayerPrimitive.Prime p ∧ p ∣ payload P Q n ∧
      OddAt p (defect P Q p) := by
  rw [clean_iff hp hn]
  change (¬Square (payload P Q n)) ↔ _
  constructor
  · intro h
    obtain ⟨p,r,o⟩ := nonsquare_odd h
    have d := LucasSquareClass.odd_dvd o
    have law := defect_exact hp hn d r (dvd_refl p)
    obtain ⟨j,first,last⟩ := o.exact r
    exact ⟨p,r,d,exact_odd r (r:=j) ((law _).mp first) (mt (law _).mpr last)⟩
  rintro ⟨p,r,d,o⟩
  obtain ⟨j,first,last⟩ := o.exact r
  have law := defect_exact hp hn d r (dvd_refl p)
  exact odd_nonsquare r (exact_odd r (r:=j) ((law _).mpr first) (mt (law _).mp last))

#print axioms defect_dvd
#print axioms defect_exact
#print axioms defect_iff

end Granville.Audit28
