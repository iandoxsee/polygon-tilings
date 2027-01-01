import SquarefreeScreen
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

/-- The sampled discriminant contains a full square of the returning prime.
The repeated-root expansion therefore gives the exact exponent. -/
theorem returnOnce (hp : Admissible P Q) (pr : LayerPrimitive.Prime r) (big : 5 ≤ r)
    (dm : (r:ℤ)^2 ∣ P^2-4*Q) :
    (r:ℤ) ∣ U P Q r ∧ ¬(r:ℤ)^2 ∣ U P Q r := by
  have rr : (r:ℤ) ∣ P^2-4*Q := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) dm
  refine ⟨(LucasDiscriminant.ramified pr (admissibleCp hp) rr r).mpr (dvd_refl _),?_⟩
  have free : ¬ (r:ℤ) ∣ P := by
    intro h
    have f := dvd_sub (dvd_pow h (by decide : 2 ≠ 0)) rr
    rw [sub_sub_cancel] at f
    have t := (pr.zsplit f).resolve_right (admissibleCp hp r pr h)
    have d : r ∣ 4 := by simpa using cast_dvd.mpr t
    have := Nat.le_of_dvd (by decide) d
    omega
  intro high
  obtain ⟨y,e⟩ := LucasDiscriminant.repeated P Q (r-1)
  rw [Nat.sub_add_cancel (by omega),← Nat.cast_succ, show (r-1).succ = r by omega] at e
  have v := dvd_mul_of_dvd_right high ((2:ℤ)^(r-1))
  rw [e] at v
  have z := dvd_sub v (dvd_mul_of_dvd_left dm y)
  rw [add_sub_cancel_right,sq] at z
  have t := (mul_dvd_mul_iff_left (by positivity : (r:ℤ) ≠ 0)).mp z
  apply pr.powfree (mt cast_dvd.mp free) (r-1)
  simpa only [Int.natAbs_pow] using cast_dvd.mpr t

lemma dropFactor {a b : ℕ} (ha : 0 < a) : Square (a^2*b) ↔ Square b := by
  constructor
  · rintro ⟨z,e⟩
    rw [← sq] at e
    have d := (Nat.pow_dvd_pow_iff (a:=a) (b:=z) (by decide : 2 ≠ 0)).mp ⟨b,e.symm⟩
    obtain ⟨u,rfl⟩ := d
    rw [mul_pow] at e
    exact ⟨u,(Nat.mul_left_cancel (pow_pos ha _) e).trans (sq u)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨a*u,by rw [sq]; ac_rfl⟩

theorem returnNotSquare (hp : Admissible P Q) (sf : Squarefree n)
    (en : n = 1*LucasCube.rad s) (cs : Complete n s)
    (ret : ReturnAt P Q n r) : ¬Square (cube P Q 1 s) := by
  obtain ⟨cand,big,d,gt,eq,un,law,_⟩ := ret
  have pr := cand.1
  have rp : 0 < r := by omega
  have dp : 0 < d := by omega
  have per := List.perm_cons_erase ((cs r).mpr ⟨pr,cand.2.1⟩)
  obtain ⟨e,c⟩ := LucasCube.perm P Q per
  rw [e,one_mul,LucasCube.rad,mul_comm,eq] at en
  have l := Nat.eq_of_mul_eq_mul_right rp en
  have ps : ∀ a ∈ s.erase r, LayerPrimitive.Prime a :=
    fun a ha => ((cs a).mp (List.mem_of_mem_erase ha)).1
  have cop : Nat.Coprime d r := (Nat.squarefree_mul_iff.mp (eq ▸ sf : Squarefree (d*r))).1
  have no (j) (jp : 0 < j) (lt : j < d) : ¬(r:ℤ) ∣ U P Q j :=
    fun h => Nat.not_dvd_of_pos_of_lt jp lt ((law _).mp h)
  obtain ⟨b,eb,fb⟩ := top_only (P:=P) (Q:=Q) pr (by decide : 0<1) ps
    (by rw [one_mul,← l];exact no)
  obtain ⟨bp,sample,_⟩ := powerPair hp rp
  have ur : ¬(r:ℤ) ∣ U P Q r := by
    intro h
    have dr := (law _).mp h
    have one := cop.eq_one_of_dvd dr
    omega
  obtain ⟨a,ea,fa⟩ := top_only (P:=V P Q r) (Q:=Q^r) pr (by decide : 0<1) ps (by
    rw [one_mul,← l]
    intro j jp jl h
    have y : (r:ℤ) ∣ U P Q (r*j) := by rw [sample];exact dvd_mul_of_dvd_right h _
    exact Nat.not_dvd_of_pos_of_lt jp jl (cop.dvd_of_dvd_mul_left ((law _).mp y)))
  have scale (t : List ℕ) (j : ℕ) :
      ∃ z, cube P Q (r*j) t = z*cube (V P Q r) (Q^r) j t ∧ ¬r ∣ z := by
    induction t generalizing j with
    | nil => exact ⟨_,by rw [cube,cube,sample,Int.natAbs_mul],mt cast_dvd.mp ur⟩
    | cons k t ih =>
      obtain ⟨x,hx,fx⟩ := ih j
      obtain ⟨y,hy,fy⟩ := ih (j*k)
      exact ⟨x*y,by rw [cube,cube,mul_assoc,hx,hy];ac_rfl,fun h => (pr.split h).elim fx fy⟩
  obtain ⟨z,ez,fz⟩ := scale (s.erase r) 1
  rw [mul_one,ea,one_mul,← l] at ez
  rw [one_mul,← l] at eb
  have clean : ¬ r ∣ b*(z*a) := fun h =>
    (pr.split h).elim fb (fun g => (pr.split g).elim fz fa)
  have mult : U P Q r * U (V P Q r) (Q^r) d = U P Q d * U (V P Q d) (Q^d) r := by
    rw [← sample, ← (powerPair hp dp).2.1,mul_comm r]
  have abs := congrArg Int.natAbs mult
  rw [Int.natAbs_mul,Int.natAbs_mul] at abs
  obtain ⟨ap,x,disc⟩ := powerPair hp dp
  have div := (law d).mpr (dvd_refl _)
  obtain ⟨u,v⟩ := returnOnce ap pr big (by rw [disc];exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd div 2) _)
  have first : r ∣ (U (V P Q d) (Q^d) r).natAbs := cast_dvd.mpr u
  have once := mt (intpow (i:=2)).mp v
  intro sqr
  rw [c,cube,one_mul,eb,ez] at sqr
  have h : Square ((U P Q r).natAbs^2 *
      (b*(U P Q d).natAbs*(z*(a*(U (V P Q r) (Q^r) d).natAbs)))) :=
    (dropFactor (Int.natAbs_pos.mpr (hp.2.2.2.2 _ rp))).mpr sqr
  have hy : Square ((U P Q d).natAbs^2 *
      ((U P Q r).natAbs * (b*(z*a)) * (U (V P Q d) (Q^d) r).natAbs)) := by
    rw [sq,show (U P Q d).natAbs * (U P Q d).natAbs *
      ((U P Q r).natAbs * (b*(z*a)) * (U (V P Q d) (Q^d) r).natAbs) =
      (U P Q d).natAbs * (U P Q r).natAbs * (b*(z*a)) *
      ((U P Q d).natAbs*(U (V P Q d) (Q^d) r).natAbs) by ac_rfl, ← abs]
    rw [sq] at h
    convert h using 1
    ac_rfl
  have f : ¬ r ∣ (U P Q r).natAbs * (b*(z*a)) :=
    fun g => (pr.split g).elim (mt cast_dvd.mp ur) clean
  exact odd_nonsquare pr (exact_odd pr (r:=0) (by simpa using (dvd_mul_of_dvd_right first ((U P Q r).natAbs*(b*(z*a))))) (mt (pr.cancel f 2).mp once))
    ((dropFactor (Int.natAbs_pos.mpr (hp.2.2.2.2 _ dp))).mp hy)

#print axioms returnOnce
#print axioms returnNotSquare
end Granville
