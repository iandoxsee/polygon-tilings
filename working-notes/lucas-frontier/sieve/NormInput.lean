import NormLink
import NormRoot

/-! The odd part of the coefficient selects a sum or a difference.
Both reduce to the same primitive trace. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CycloFixed
variable {m D : ℕ} {P Q u : ℤ}

theorem inverse_z (hm : 3<m) : z m * bar hm (z m) = 1 := by
  rw [bar_z,←pow_succ',Nat.sub_add_cancel (by omega), (z_prim hm).pow_eq_one]

theorem odd8 (op : P%2=1) : (8:ℤ) ∣ P^2-1 := by
  have h : (P:ZMod 8)^2-1=0 := by
    have r := congrArg (fun x : ℤ => (x:ZMod 8)) (show P=2*(P/2)+1 by omega)
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at r
    rw [r]
    exact (by decide : ∀ x : ZMod 8, (2*x+1)^2-1=0) _
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P^2-1) 8).mp (by push_cast;exact h)

theorem odd_reduce {c : O m} (hu : Odd u) (h : (2:O m) ∣ c-1) :
    (2:O m) ∣ (u:O m)*c-1 := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨b,hb⟩ := h
  refine ⟨(k:O m)*c+b,?_⟩
  rw [hk]
  push_cast
  linear_combination hb

theorem plus_input (hm : 3<m) (om : Odd m) (sf : Squarefree m)
    (dd : D∣m) (hu : Odd u) (res : D%4=1) :
    ∃ (c : O m) (x : F m), c^2= (D:O m)*(u:O m)^2 ∧
      i hm x=c*(z m+bar hm (z m)) ∧ (2:O m) ∣ i hm x-i hm (theta m) := by
  obtain ⟨b,bs,bf,bo⟩ := norm_root hm om (sf.squarefree_of_dvd dd) dd res
  let c := (u:O m)*b
  have h : bar hm (c*(z m+bar hm (z m))) = c*(z m+bar hm (z m)) := by
    unfold c
    rw [map_mul,map_mul,map_intCast,bf,map_add,inv hm (z m)]
    ring
  obtain ⟨x,hx⟩ := (fixed hm _).mp h
  refine ⟨c,x,by unfold c;rw [mul_pow,bs,mul_comm],hx,?_⟩
  obtain ⟨k,hk⟩ := odd_reduce hu bo
  rw [hx,theta_image hm,←bar_z hm]
  refine ⟨k*(z m+bar hm (z m)),?_⟩
  unfold c
  linear_combination (z m+bar hm (z m))*hk

theorem minus_input (hm : 3<m) (om : Odd m) (sf : Squarefree m)
    (dd : D∣m) (hu : Odd u) (res : D%4=3) :
    ∃ (c : O m) (x : F m), c^2= -(D:O m)*(u:O m)^2 ∧
      i hm x=c*(z m-bar hm (z m)) ∧ (2:O m) ∣ i hm x-i hm (theta m) := by
  obtain ⟨b,bs,bf,bo⟩ := norm_root_neg hm om (sf.squarefree_of_dvd dd) dd res
  let c := (u:O m)*b
  have h : bar hm (c*(z m-bar hm (z m))) = c*(z m-bar hm (z m)) := by
    unfold c
    rw [map_mul,map_mul,map_intCast,bf,map_sub,inv hm (z m)]
    ring
  obtain ⟨x,hx⟩ := (fixed hm _).mp h
  refine ⟨c,x,by unfold c;rw [mul_pow,bs,mul_comm],hx,?_⟩
  obtain ⟨k,hk⟩ := odd_reduce hu bo
  rw [hx,theta_image hm,←bar_z hm]
  refine ⟨k*(z m-bar hm (z m))-bar hm (z m),?_⟩
  unfold c
  linear_combination (z m-bar hm (z m))*hk
#print axioms plus_input
#print axioms minus_input
end FirstPrimes.CycloFixed
