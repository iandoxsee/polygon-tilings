import AboveThirty
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}

theorem admissibleCp (hp : Admissible P Q) : LucasDiscriminant.Coprime P Q := by
  intro p pr h k
  have z : _root_.Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr
    (by rw [Int.natAbs_natCast]; exact Nat.prime_def.mpr pr)
  exact z.not_isUnit (hp.2.2.1.isUnit_of_dvd' h k)

theorem rankNeighbor (mp : 0 < m) (pr : Nat.Prime r) (odd : 2 < r)
    (un : ¬(r:ℤ) ∣ P^2-4*Q)
    (law : ∀ j, (r:ℤ) ∣ U P Q j ↔ m ∣ j) :
    m ∣ r-1 ∨ m ∣ r+1 := by
  let _ : Fact (Nat.Prime r) := ⟨pr⟩
  let F := AlgebraicClosure (ZMod r)
  have inj : Function.Injective (algebraMap (ZMod r) F) := (algebraMap (ZMod r) F).injective
  have zero (z : ℤ) : (z:F) = 0 ↔ (r:ℤ) ∣ z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← inj.eq_iff, map_intCast, map_zero]
  have fr (z : ℤ) : (z:F)^r = z := by
    simpa only [map_pow,map_intCast] using congrArg (algebraMap (ZMod r) F)
      (ZMod.pow_card (z:ZMod r))
  have two : (2:F) ≠ 0 := by
    have h : ¬(r:ℤ) ∣ (2:ℤ) := by
      intro h
      have d : r ∣ 2 := by simpa using cast_dvd.mpr h
      exact odd.not_ge (Nat.le_of_dvd (by decide) d)
    simpa using mt (zero 2).mp h
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((P:F)^2-4*Q) (by decide : 0 < 2)
  let a := ((P:F)+z)/2
  let b := ((P:F)-z)/2
  have sum : (P:F) = a+b := by
    unfold a b
    rw [← add_div, eq_div_iff two]
    ring
  have mul : (Q:F) = a*b := by
    unfold a b
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero two two)]
    linear_combination hz
  have ne : a-b ≠ 0 := by
    intro e
    apply un
    rw [← zero]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_pow]
    rw [sum,mul,sub_eq_zero.mp e]
    ring
  have hit (j) (eq : a^j = b^j) : m ∣ j := by
    rw [← law, ← zero]
    have h : (a-b)*(U P Q j:F) = a^j-b^j := LucasContact.binet a b sum mul j
    rw [eq, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left ne
  have s : a^r+b^r = a+b := by rw [← add_pow_char, ← sum, fr]
  have p : a^r*b^r = a*b := by rw [← mul_pow, ← mul, fr]
  have pair : (a^r-a)*(a^r-b) = 0 := by linear_combination a^r*s - p
  rcases mul_eq_zero.mp pair with h|h
  · have x := sub_eq_zero.mp h
    have y : b^r = b := by rw [x] at s; exact add_left_cancel s
    have qn : (Q:F) ≠ 0 := by
      intro d
      have e := (zero _).mp d
      have f := (law m).mpr (dvd_refl _)
      obtain ⟨l,el⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
      rw [el] at f
      exact LayerPrimitive.adj (Nat.prime_def.mp pr) un _ f
        (by rw [recU]; exact dvd_sub (dvd_mul_of_dvd_right f _) (dvd_mul_of_dvd_left e _))
    have ab := mul_ne_zero_iff.mp (mul ▸ qn : a*b ≠ 0)
    left
    apply hit
    have one (c : F) (nc : c ≠ 0) (e : c^r = c) : c^(r-1) = 1 := by
      apply mul_right_cancel₀ nc
      rw [← pow_succ, Nat.sub_add_cancel (by omega), e, one_mul]
    rw [one _ ab.1 x, one _ ab.2 y]
  · have x := sub_eq_zero.mp h
    have y : b^r = a := by rw [x,add_comm a b] at s; exact add_left_cancel s
    right
    apply hit
    rw [pow_succ,pow_succ,x,y,mul_comm]

#print axioms rankNeighbor

theorem squarefreeList (sf : Squarefree n) (pos : 0 < n) :
    ∃ s, n = 1 * LucasCube.rad s ∧ Complete n s ∧ s.Nodup := by
  have e (l : List ℕ) : LucasCube.rad l = l.prod := by
    induction l with
    | nil => rfl
    | cons h t ih => simp [LucasCube.rad,ih]
  refine ⟨n.primeFactorsList,by rw [one_mul,e,Nat.prod_primeFactorsList pos.ne'],?_,
    (Nat.squarefree_iff_nodup_primeFactorsList pos.ne').mp sf⟩
  intro p
  rw [Nat.mem_primeFactorsList pos.ne']
  exact and_congr Nat.prime_def Iff.rfl

/-- The exact old rank, including the possible ramified prime-index case. -/
theorem squarefreeReturn (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (en : n = 1*LucasCube.rad s) (cs : Complete n s) (nd : s.Nodup)
    (bad : ¬HasWitness P Q n) (pr : LayerPrimitive.Prime r)
    (o : OddAt r (cube P Q 1 s)) :
    Candidate n r ∧ (n = r ∧ (r:ℤ) ∣ P^2-4*Q ∨
      ∃ d, 1 < d ∧ n = d*r ∧ ¬(r:ℤ) ∣ P^2-4*Q ∧
        (∀ j, (r:ℤ) ∣ U P Q j ↔ d ∣ j) ∧ (d ∣ r-1 ∨ d ∣ r+1)) := by
  have cp := admissibleCp hp
  have pos : 0 < n := by omega
  have rn : r ∣ n := by
    by_contra off
    exact bad (inside cp (by decide) pos en cs nd pr off o)
  have cand := restriction cp (by decide) pos en cs nd pr rn o
  refine ⟨cand,?_⟩
  obtain ⟨a,ha,h⟩ := locate pr (odd_divides pr o)
  have rp := pr.1
  have root : ∃ d, 0 < d ∧ (∀ j, (r:ℤ) ∣ U P Q j ↔ d ∣ j) := by
    by_cases hd : (r:ℤ) ∣ P^2-4*Q
    · exact ⟨r,by omega,LucasDiscriminant.ramified pr cp hd⟩
    obtain ⟨d,dp,_,law⟩ := firstLaw pr hd (Nat.pos_of_dvd_of_pos
      (Nat.mul_dvd_mul_left 1 ha) (en ▸ pos : 0 < 1*LucasCube.rad s)) h
    exact ⟨d,dp,law⟩
  obtain ⟨d,dp,law⟩ := root
  have dn : d ∣ n := dvd_trans ((law _).mp h) (by rw [en]; exact Nat.mul_dvd_mul_left _ ha)
  obtain ⟨k,eq⟩ := dn
  have only (q) (hq : LayerPrimitive.Prime q) (qk : q ∣ k) : r = q := by
    by_contra ne
    have qn : q ∣ n := by rw [eq]; exact dvd_mul_of_dvd_right qk _
    have per := List.perm_cons_erase ((cs q).mpr ⟨hq,qn⟩)
    obtain ⟨e,hc⟩ := LucasCube.perm P Q per
    have no := (List.nodup_cons.mp (per.nodup_iff.mp nd)).1
    have pr' : ∀ x ∈ s.erase q, LayerPrimitive.Prime x :=
      fun x hx => ((cs x).mp (List.mem_of_mem_erase hx)).1
    rw [hc] at o
    apply not_even pr o
    apply cancel_face pr (LucasDiscriminant.consecutive pr cp) hq (distinct pr hq ne)
      (fun t => no (hit hq pr' t)) law
    apply (law _).mpr
    have e1 : n/q=1*LucasCube.rad (s.erase q) := by
      rw [en,e,LucasCube.rad,one_mul,one_mul,Nat.mul_div_cancel_left _ (by have := hq.1;omega : 0<q)]
    rw [←e1, Nat.dvd_div_iff_mul_dvd qn,Nat.mul_comm,eq]
    exact Nat.mul_dvd_mul_left _ qk
  have hitd := (law d).mpr (dvd_refl _)
  have first : ∀ j, 0 < j → j < d → ¬ (r:ℤ) ∣ U P Q j :=
    fun j pj jl z => Nat.not_dvd_of_pos_of_lt pj jl ((law _).mp z)
  by_cases one : k = 1
  · rw [one,mul_one] at eq
    have ram : (r:ℤ) ∣ P^2-4*Q := by
      by_contra hd
      exact LucasRank.off_index pr hd dp hitd first (eq ▸ rn)
    have dr := (law r).mp ((LucasDiscriminant.ramified pr cp ram r).mpr (dvd_refl _))
    exact .inl ⟨Nat.dvd_antisymm (eq ▸ dr) rn,ram⟩
  right
  obtain ⟨q,hq,qk⟩ := Nat.exists_prime_and_dvd one
  have rk : r ∣ k := (only q (Nat.prime_def.mp hq) qk).symm ▸ qk
  have clean := (Nat.squarefree_iff_prime_squarefree.mp sf) r (Nat.prime_def.mpr pr)
  obtain ⟨t,et⟩ := rk
  have t1 : t = 1 := by
    by_contra nt
    obtain ⟨l,hl,lt⟩ := Nat.exists_prime_and_dvd nt
    have re := only l (Nat.prime_def.mp hl) (dvd_trans lt ⟨r,et.trans (mul_comm _ _)⟩)
    subst l
    apply clean
    rw [eq,et]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left _ lt) _
  rw [t1,mul_one] at et
  rw [et] at eq
  have d1 : 1 < d := by
    by_contra! low
    rw [show d = 1 by omega,U] at hitd
    exact (Nat.ne_of_gt rp) (Nat.eq_one_of_dvd_one (by simpa using cast_dvd.mpr hitd))
  have un : ¬ (r:ℤ) ∣ P^2-4*Q := by
    intro hd
    have rd := (LucasDiscriminant.ramified pr cp hd d).mp hitd
    apply clean
    rw [eq]
    exact Nat.mul_dvd_mul rd (dvd_refl r)
  have large : 2 < r := by
    have lim := LucasRank.rank_bound pr un dp hitd first
    by_contra! le
    rw [show r=2 by omega] at eq
    omega
  exact ⟨d,d1,eq,un,law,rankNeighbor dp (Nat.prime_def.mpr pr) large un law⟩

#print axioms squarefreeReturn
end Granville
