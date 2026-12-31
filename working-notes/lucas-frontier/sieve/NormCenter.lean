import NormRoot

/-! An odd square multiple of a real signed radical lies in the fixed
order and is one modulo two. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CycloFixed

private theorem descend {R B : Type} [CommRing R] [CommRing B] [IsDomain R] [CharZero R]
    (j : B →+* R) (inj : Function.Injective j) (bar : R →+* R)
    (fixed : ∀ c, bar c = c ↔ ∃ b, j b = c)
    {D : ℕ} {a u r : ℤ} (hr : u=2*r+1) (shape : a=(D:ℤ)*u^2)
    {c t : R} (hc : c^2=(D:R)) (fc : bar c=c) (ht : c-1=2*t) :
    ∃ w : B, w^2=(a:B) ∧ (2:B) ∣ w-1 := by
  have ft : bar t=t := by
    have e := congrArg (bar) ht
    rw [map_sub,fc,map_one,map_mul,map_ofNat,ht] at e
    exact mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num) e.symm
  obtain ⟨b,hb⟩ := (fixed c).mp fc
  obtain ⟨s,hs⟩ := (fixed t).mp ft
  refine ⟨b*(u:B), inj ?_,s*(u:B)+(r:B),inj ?_⟩
  · rw [shape,map_pow,map_mul,hb,map_intCast,mul_pow,hc,map_intCast]
    push_cast
    rfl
  · rw [map_sub,map_mul,map_intCast,hb,map_one,map_mul,map_ofNat,map_add,map_mul,hs,
      map_intCast,map_intCast,hr]
    push_cast
    linear_combination (2*(r:R)+1)*ht

theorem norm_center {m D : ℕ} {a u : ℤ}
    (hm : 3<m) (om : Odd m) (sf : Squarefree m) (dd : D∣m)
    (hu : Odd u) (shape : a = (D:ℤ)*u^2) (ha : a%4=1) :
    ∃ w : F m, w^2=(a:F m) ∧ (2:F m) ∣ w-1 := by
  obtain ⟨r,hr⟩ := hu
  have odd : u^2%4=1 := by
    rw [hr,show (2*r+1)^2=4*(r^2+r)+1 by ring]
    omega
  have rem : D%4=1 := by
    rw [shape,Int.mul_emod,odd] at ha
    omega
  obtain ⟨c,hc,fc,t,ht⟩ := norm_root hm om (sf.squarefree_of_dvd dd) dd rem
  exact descend (i hm) (inj hm) (bar hm) (fixed hm) hr shape hc fc ht

#print axioms norm_center
end FirstPrimes.CycloFixed
