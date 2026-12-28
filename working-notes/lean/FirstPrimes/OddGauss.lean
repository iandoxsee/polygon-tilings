import FirstPrimes.TraceUnits

/-! Cyclic quadratic Gauss sums. Use an arbitrary primitive character on
the integers, so no analytic choice of the exponential is needed. -/
namespace FirstPrimes.OddGauss
open Finset
variable {K : Type} [Field K] {f : ℤ → K} {p n k : ℕ} {c : ℤ}

structure Character (n : ℕ) (f : ℤ → K) : Prop where
  add : ∀ i j, f (i+j)=f i*f j
  ker : ∀ i, f i=1 ↔ (n:ℤ) ∣ i

def G (n : ℕ) (f : ℤ → K) (c : ℤ) := ∑ i ∈ range n, f (c*(i:ℤ)^2)

theorem periodic (h : Character n f) {i j : ℤ} (e : i ≡ j [ZMOD (n:ℤ)]) : f i=f j := by
  calc
    _ = f (i+(j-i)) := by rw [h.add,(h.ker _).mpr (Int.modEq_iff_dvd.mp e),mul_one]
    _ = _ := by rw [add_sub_cancel]

theorem orthogonal (h : Character n f) (x : ℤ) (nd : ¬ (n:ℤ) ∣ x)
    (m : ℕ) (d : (n:ℤ) ∣ x*m) : ∑ i ∈ range m, f (x*i)=0 := by
  let a := fun i : ℕ => f (x*i)
  have e := (sum_range_succ a m).symm.trans (sum_range_succ' a m)
  have t : a m = a 0 := by
    unfold a
    rw [(h.ker _).mpr d,Nat.cast_zero,mul_zero,(h.ker _).mpr (dvd_zero _)]
  rw [t] at e
  have z := add_right_cancel e
  have u : ∑ i ∈ range m, a (i+1) = f x * ∑ i ∈ range m, a i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold a
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm,h.add]
  rw [u] at z
  exact (mul_eq_zero.mp (show (f x-1)*(∑ i ∈ range m, a i)=0 by
    rw [sub_mul,one_mul,← z,sub_self])).resolve_left (sub_ne_zero.mpr (mt (h.ker x).mp nd))

theorem transport [NeZero p] (g : ZMod p → K) :
    ∑ i : ZMod p, g i = ∑ i ∈ range p, g i := by
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ e => ZMod.val_injective _ e) ?_ ?_
  · exact fun b hb => ⟨b,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hb)⟩
  · intro i _;rw [ZMod.natCast_zmod_val]

theorem weigh [Fact p.Prime] (op : Odd p) (g : ZMod p → K) :
    ∑ i : ZMod p, g (i^2) =
      ∑ y : ZMod p, (↑(quadraticChar (ZMod p) y) + 1)*g y := by
  rw [← sum_fiberwise univ (fun i : ZMod p => i^2)]
  apply sum_congr rfl
  intro y _
  have hp : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n];rw [Nat.odd_iff] at op;omega
  have ct := congrArg (Int.castRingHom K) (quadraticChar_card_sqrts hp y)
  simp only [Int.coe_castRingHom,Int.cast_natCast,Int.cast_add,Int.cast_one] at ct
  rw [← ct]
  have eq : {x : ZMod p | x^2 = y}.toFinset =
      univ.filter (fun x : ZMod p => x^2=y) := by ext;simp
  rw [eq,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl (fun i hi => congrArg g (mem_filter.mp hi).2)

theorem prime [Fact p.Prime] (op : Odd p) (h : Character p f)
    (nc : ¬ (p:ℤ) ∣ c) : G p f c = (jacobiSym c p:K) * G p f 1 := by
  let g := fun i : ZMod p => f (i.val:ℤ)
  have val (a : ℤ) : g (a:ZMod p)=f a := by
    apply periodic h
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  have quad (a : ℤ) : G p f a = ∑ i : ZMod p, g (a*i^2) := by
    rw [G,transport]
    apply sum_congr rfl
    intro i _
    rw [← val (a*(i:ℤ)^2)]
    push_cast
    rfl
  have total (a : ℤ) (na : ¬ (p:ℤ) ∣ a) : ∑ i : ZMod p, g (a*i) = 0 := by
    rw [transport,← orthogonal h a na p (dvd_mul_left _ _)]
    apply sum_congr rfl
    intro i _
    simpa only [Int.cast_mul,Int.cast_natCast] using val (a*i)
  have pr : p.Prime := Fact.out
  have t1 := total 1 (by exact_mod_cast pr.not_dvd_one)
  simp only [Int.cast_one,one_mul] at t1
  have tc := total c nc
  have nz : (c:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp nc
  have e := Equiv.sum_comp (Equiv.mulLeft₀ (c:ZMod p) nz)
    (fun y => (↑(quadraticChar (ZMod p) y):K)*g y)
  have lc : jacobiSym c p = quadraticChar (ZMod p) (c:ZMod p) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym];rfl
  have hq : G p f 1 = ∑ y : ZMod p, (↑(quadraticChar (ZMod p) y):K)*g y := by
    rw [quad];simp only [Int.cast_one,one_mul]
    rw [weigh op g];simp only [add_mul,one_mul,sum_add_distrib,t1,add_zero]
  rw [hq,← e,quad,weigh op (fun a => g (c*a)),lc]
  simp only [add_mul,one_mul,sum_add_distrib,tc,add_zero,Equiv.mulLeft₀_apply,map_mul,Int.cast_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have sq := jacobiSym.sq_one (a:=c) (b:=p) (by
    change c.natAbs.gcd (p:ℤ).natAbs = 1
    rw [Int.natAbs_natCast]
    exact (pr.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr nc)).symm.gcd_eq_one)
  rw [lc] at sq
  have u := congrArg (Int.castRingHom K) sq
  simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_one] at u
  rw [← mul_assoc,← mul_assoc,← pow_two,u,one_mul]

theorem boxes (h : Character (p*k) f) (hp : 0<p) (hk : 0<k)
    (l : ℕ) (co : k.Coprime l) (c : ℤ) :
    G (p*k) f c = ∑ j ∈ range k, ∑ i ∈ range p,
      f (c*((k:ℤ)*i+l*j)^2) := by
  let s := range k ×ˢ range p
  let g := fun z : ℕ × ℕ => (k*z.2+l*z.1)%(p*k)
  have inj : Set.InjOn g ↑s := by
    rintro ⟨j,i⟩ hij ⟨b,a⟩ hab eq
    have e : k*i+l*j ≡ k*a+l*b [MOD p*k] := eq
    have small := e.of_dvd (dvd_mul_left k p)
    have em : k*i ≡ k*a [MOD k] := by simp [Nat.ModEq]
    have v := Nat.ModEq.cancel_left_of_coprime co.gcd_eq_one (em.add_left_cancel small)
    simp only [s,mem_coe,mem_product,mem_range] at hij hab
    have jb := v.eq_of_lt_of_lt hij.1 hab.1
    subst b
    have w := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e
    rw [mul_comm p k] at w
    rw [(Nat.ModEq.mul_left_cancel' hk.ne' w).eq_of_lt_of_lt hij.2 hab.2]
  have im : s.image g = range (p*k) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨z,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.mod_lt _ (mul_pos hp hk))
    rw [card_image_iff.mpr inj,card_range,card_product,card_range,card_range,mul_comm]
  unfold G
  rw [← im,sum_image inj,sum_product]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  apply periodic h
  apply Int.ModEq.mul_left
  apply Int.ModEq.pow
  rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,Int.natCast_modEq_iff]
  exact Nat.mod_mod _ _

theorem scale (h : Character (p*k) f) (hp : 0<p) (co : k.Coprime p) :
    Character k (fun z => f ((p:ℤ)^2*z)) := by
  constructor
  · intros;rw [mul_add,h.add]
  intro i
  rw [h.ker,Nat.cast_mul,sq,mul_assoc,mul_dvd_mul_iff_left (by omega : (p:ℤ)≠0)]
  exact ⟨fun d => co.isCoprime.dvd_of_dvd_mul_left d,fun d => dvd_mul_of_dvd_right d _⟩

theorem split (h : Character (p*k) f) (hp : 0<p) (hk : 0<k)
    (co : k.Coprime p) (c : ℤ) :
    G (p*k) f c = G k (fun z => f ((p:ℤ)^2*z)) c * G p (fun z => f ((k:ℤ)^2*z)) c := by
  rw [boxes h hp hk p co,G,G,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← h.add]
  apply periodic h
  rw [Int.modEq_iff_dvd,Nat.cast_mul]
  exact ⟨-2*c*j*i,by ring⟩

theorem lift (h : Character (p*(p*k)) f) (pr : p.Prime) (hk : 0<k) (op : Odd p)
    (nc : ¬(p:ℤ) ∣ c) :
    G (p*(p*k)) f c = p * G k (fun z => f ((p:ℤ)^2*z)) c := by
  have hp := pr.pos
  have pp := Nat.prime_iff_prime_int.mp pr
  have kp := mul_pos hp hk
  rw [boxes h hp kp 1 (Nat.coprime_one_right _)]
  let g := fun j : ℕ => f (c*(j:ℤ)^2)
  have line (j : ℕ) :
      ∑ i ∈ range p, f (c*((↑(p*k:ℕ):ℤ)*i+(1:ℕ)*j)^2) =
        if p ∣ j then (p:K)*g j else 0 := by
    let a := 2*c*↑(p*k:ℕ)*(j:ℤ)
    have shift (i : ℕ) :
        f (c*((↑(p*k:ℕ):ℤ)*i+(1:ℕ)*j)^2) = g j * f (a*i) := by
      unfold g a
      rw [← h.add]
      apply periodic h
      rw [Int.modEq_iff_dvd]
      exact ⟨-c*k*i^2,by push_cast;ring⟩
    simp only [shift,← mul_sum]
    split
    next dj =>
      have e (i : ℕ) : f (a*i)=1 := by
        rw [h.ker]
        obtain ⟨d,rfl⟩ := dj
        exact ⟨2*c*d*i,by unfold a;push_cast;ring⟩
      simp [e];ring
    next nd =>
      rw [orthogonal h a _ p _,mul_zero]
      · intro dv
        unfold a at dv
        rw [Nat.cast_mul (m:=p) (n:=p*k),mul_comm (p:ℤ),mul_comm (2*c),mul_assoc,
          mul_dvd_mul_iff_left (by omega : (↑(p*k:ℕ):ℤ) ≠ 0)] at dv
        have d2 : ¬ (p:ℤ) ∣ 2 := by
          have : ¬p ∣ 2 := fun d => by
            have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d
            rw [Nat.odd_iff] at op;omega
          exact_mod_cast this
        exact nd (Int.natCast_dvd_natCast.mp ((pp.dvd_or_dvd dv).resolve_left
          (fun d => (pp.dvd_or_dvd d).elim d2 nc)))
      · exact ⟨2*c*j,by unfold a;push_cast;ring⟩
  simp only [line,← sum_filter,← mul_sum]
  congr 1
  symm
  refine sum_bij (fun j _ => p*j) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hp),
      dvd_mul_right _ _⟩
  · exact fun _ _ _ _ ht => Nat.eq_of_mul_eq_mul_left hp ht
  · intro i hi
    obtain ⟨l,⟨j,rfl⟩⟩ := mem_filter.mp hi
    exact ⟨j,mem_range.mpr ((Nat.mul_lt_mul_left hp).mp (mem_range.mp l)),rfl⟩
  · intro i _
    unfold g
    push_cast
    congr 1;ring

/-- The multiplier formula, including modulus 1 and all odd prime powers. -/
theorem multiplier (o : Odd n) (h : Character n f) (co : c.natAbs.Coprime n) :
    G n f c = (jacobiSym c n:K)*G n f 1 := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases ne : n=1
    · subst n;simp [G]
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd ne
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨op,ok⟩ := Nat.odd_mul.mp o
    obtain ⟨cp,ck⟩ := Nat.coprime_mul_iff_right.mp co
    have pc := hp.coprime_iff_not_dvd.mp cp.symm
    have nc : ¬(p:ℤ) ∣ c := mt Int.natCast_dvd.mp pc
    have kp : 0<k := by rw [Nat.odd_iff] at ok;omega
    have lt := lt_mul_of_one_lt_left kp hp.one_lt
    by_cases dv : p ∣ k
    · obtain ⟨m,rfl⟩ := dv
      obtain ⟨_,om⟩ := Nat.odd_mul.mp ok
      have cm := (Nat.coprime_mul_iff_right.mp ck).2
      have mp := Nat.pos_of_dvd_of_pos (dvd_mul_left m p) kp
      have small : Character m (fun i => f ((p:ℤ)^2*i)) := by
        constructor
        · intros;rw [mul_add,h.add]
        intro i
        rw [h.ker,Nat.cast_mul,Nat.cast_mul,← mul_assoc,sq,
          mul_dvd_mul_iff_left (by have := hp.pos;positivity : (p:ℤ)*p ≠ 0)]
      have jp : jacobiSym c p ^ 2 = 1 := jacobiSym.sq_one (by
        change c.natAbs.gcd (p:ℤ).natAbs = 1
        rw [Int.natAbs_natCast];exact cp.gcd_eq_one)
      have je : jacobiSym c (p*(p*m)) = jacobiSym c m := by
        rw [jacobiSym.mul_right' _ hp.ne_zero kp.ne',jacobiSym.mul_right' _ hp.ne_zero mp.ne',
          ← mul_assoc,← sq,jp,one_mul]
      rw [lift h hp mp op nc,lift h hp mp op (by exact_mod_cast hp.not_dvd_one),
        ih m (lt_trans (lt_mul_of_one_lt_left mp hp.one_lt) lt) om small cm,je]
      ring
    have kr := (hp.coprime_iff_not_dvd.mpr dv).symm
    have hk := scale h hp.pos kr
    have ht := scale (show Character (k*p) f by rw [mul_comm k p];exact h) kp kr.symm
    rw [split h hp.pos kp kr c,split h hp.pos kp kr 1,
      ih k lt ok hk ck,prime op ht nc,jacobiSym.mul_right' _ hp.ne_zero kp.ne',Int.cast_mul]
    ring

theorem ratio (o : Odd n) (h : Character n f) {a : ℤ}
    (ca : a.natAbs.Coprime n) (cc : c.natAbs.Coprime n) :
    G n f (a*c) = (jacobiSym c n:K)*G n f a := by
  rw [multiplier o h (by rw [Int.natAbs_mul];exact ca.mul_left cc),multiplier o h ca,
    jacobiSym.mul_left,Int.cast_mul]
  ring

theorem shiftG (h : Character n f) (hn : 0<n) (c : ℤ) (i : ℕ) :
    ∑ j ∈ range n, f (c*((i:ℤ)+j)^2) = G n f c := by
  letI : NeZero n := ⟨hn.ne'⟩
  let g := fun j : ZMod n => f (c*(j.val:ℤ)^2)
  have e := Equiv.sum_comp (Equiv.addLeft (i:ZMod n)) g
  rw [transport,transport] at e
  calc
    _ = ∑ j ∈ range n, g ((i:ZMod n)+j) := by
      apply sum_congr rfl
      intro j _
      apply periodic h
      apply Int.ModEq.mul_left
      apply Int.ModEq.pow
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    _ = _ := by
      apply e.trans
      apply sum_congr rfl
      intro j hj
      simp only [g,ZMod.val_natCast_of_lt (mem_range.mp hj)]

theorem norm (o : Odd n) (h : Character n f) (co : c.natAbs.Coprime n) :
    G n f c * G n f (-c) = (n:K) := by
  have hn : 0<n := by have := Nat.odd_iff.mp o;omega
  have inner (j : ℕ) (hj : j<n) :
      ∑ i ∈ range n, f (c*((i:ℤ)+j)^2) * f (-c*(i:ℤ)^2) = if j=0 then (n:K) else 0 := by
    simp only [← h.add]
    split
    next z =>
      subst j
      simp [show f 0=1 from (h.ker 0).mpr (dvd_zero _)]
    next nz =>
      have nd : ¬(n:ℤ) ∣ 2*c*j := by
        intro d
        have nc : IsCoprime (n:ℤ) c := by
          apply Int.isCoprime_iff_gcd_eq_one.mpr
          change (n:ℤ).natAbs.gcd c.natAbs=1
          rw [Int.natAbs_natCast];exact co.symm.gcd_eq_one
        have ne : IsCoprime (n:ℤ) 2 := by
          exact_mod_cast (Nat.coprime_two_right.mpr o).isCoprime
        have dj := (ne.mul_right nc).dvd_of_dvd_mul_left d
        exact hj.not_ge (Nat.le_of_dvd (by omega : 0<j) (Int.natCast_dvd_natCast.mp dj))
      have e (i : ℕ) : c*((i:ℤ)+j)^2 + -c*(i:ℤ)^2 = c*j^2 + 2*c*j*i := by ring
      simp only [e,h.add,← mul_sum]
      rw [orthogonal h _ nd n (dvd_mul_left _ _),mul_zero]
  unfold G
  rw [mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [← show ∑ j ∈ range n, f (c*((i:ℤ)+j)^2) = ∑ j ∈ range n, f (c*(j:ℤ)^2) from
      shiftG h hn c i,sum_mul]
  rw [sum_comm,sum_congr rfl (fun j hj => inner j (mem_range.mp hj))]
  simp [hn]

theorem nonzero [CharZero K] (o : Odd n) (h : Character n f) (co : c.natAbs.Coprime n) :
    G n f c ≠ 0 := by
  have hn : 0<n := by have := Nat.odd_iff.mp o;omega
  exact (mul_ne_zero_iff.mp (show G n f c * G n f (-c) ≠ 0 by
    rw [norm o h co];exact_mod_cast hn.ne')).1

end FirstPrimes.OddGauss
