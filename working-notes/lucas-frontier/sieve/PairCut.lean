import PairSpan
import Mathlib.Tactic.LinearCombination

/-! From paired floor sums with an unbounded large factor to one position vector.
Every complete block of length q cancels. Only the last partial block remains. -/
namespace FirstPrimes.PairSpan
open Finset
variable {d m h q t u j a z : ℕ}

theorem twice (x : Bit) : x+x=0 := by
  rw [← two_mul, show (2:Bit)=0 by decide,zero_mul]

def rem (d x : ℕ) : Bit := ↑(x%d)

theorem castParity {x y : ℕ} (h : x%2 = y%2) : (x:Bit) = (y:Bit) := by
  rw [← ZMod.natCast_mod x 2,h,ZMod.natCast_mod]

theorem floor_rem (hd : Odd d) (x : ℕ) :
    ((x/d:ℕ):Bit) = rem d x + (x:Bit) := by
  have g := congrArg (fun n : ℕ => (n:Bit)) (Nat.mod_add_div x d)
  have od : (d:Bit) = 1 := by
    rw [← ZMod.natCast_mod d 2,Nat.odd_iff.mp hd,Nat.cast_one]
  simp only [Nat.cast_add,Nat.cast_mul,od,one_mul] at g
  unfold rem
  exact (show ((x/d:ℕ):Bit) = ↑(x%d)+(↑(x%d)+↑(x/d):Bit) by
    rw [← add_assoc,twice,zero_add]).trans (congrArg _ g)

def word (d b c j a : ℕ) : Bit := ↑((b*j+a)/d + c*j/d + j/d + a/d : ℕ)

theorem word_rem (hd : Odd d) {b c : ℕ} (hc : (b+c+1)%2 = 0) :
    word d b c j a = rem d (b*j+a)+rem d (c*j)+rem d j+rem d a := by
  have hb : (b:Bit)+↑c+1 = 0 := by
    have H : ((b+c+1:ℕ):Bit) = 0 := by rw [← ZMod.natCast_mod _ 2,hc,Nat.cast_zero]
    simpa using H
  unfold word
  simp only [Nat.cast_add,floor_rem hd,Nat.cast_mul]
  linear_combination (j:Bit)*hb + twice (a:Bit)

theorem entry_rem (hd : Odd d) (hu : 0<u) :
    (entry a j (d,u):Bit) =
      rem d ((u-1)*j+a)+rem d (u*j)+rem d j+rem d a :=
  word_rem hd (by omega : (u-1+u+1)%2=0)

theorem rem_eq {x y : ℕ} (e : x ≡ y [MOD d]) : rem d x = rem d y := by
  unfold rem
  rw [show x%d = y%d from e]

theorem nonzero_res (hd : 1<d) (hj : j.Coprime d) : j%d ≠ 0 := by
  intro eq
  have c := hj.symm
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,eq,Nat.gcd_zero_left] at c
  omega

theorem opposite (hd : 1<d) (odd : Odd d) (hj : j.Coprime d)
    (e : j+z ≡ 0 [MOD d]) : rem d j + rem d z = 1 := by
  have nz := nonzero_res hd hj
  have h1 := Nat.mod_lt j (by omega : 0<d)
  have h2 := Nat.mod_lt z (by omega : 0<d)
  have h3 : d ∣ j%d+z%d := Nat.dvd_of_mod_eq_zero (by
    rw [← Nat.add_mod];exact e)
  have eq : j%d+z%d=d := by
    obtain ⟨k,hk⟩ := h3
    rcases k with _|_|k
    · simp at hk;omega
    · simpa using hk
    · rw [Nat.mul_succ,Nat.mul_succ] at hk;omega
  unfold rem
  rw [← Nat.cast_add,eq,← ZMod.natCast_mod d 2,Nat.odd_iff.mp odd,Nat.cast_one]

def Phase (h q : ℕ) : Prop := (∃ c, q=2*h*c+1) ∨ (∃ c, q+1=2*h*c)

theorem direction (ph : Phase h q) (dv : d ∣ h) :
    q ≡ 1 [MOD d] ∨ q+1 ≡ 0 [MOD d] := by
  rcases ph with ⟨c,hc⟩|⟨c,hc⟩
  · left
    rw [hc]
    exact (Nat.modEq_zero_iff_dvd.mpr ((dv.mul_left 2).mul_right c)).add_right 1
  · right
    rw [hc]
    exact Nat.modEq_zero_iff_dvd.mpr ((dv.mul_left 2).mul_right c)

theorem square (ph : Phase h q) (dv : d ∣ h) : q*q ≡ 1 [MOD d] := by
  rcases direction ph dv with h|h
  · exact h.mul h
  · have z := h.mul_left q
    rw [mul_add,mul_one,mul_zero] at z
    rw [add_comm] at h
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl q) (z.trans h.symm)

theorem orient (ph : Phase h q) (hd : 1<d) (dv : d ∣ h)
    (od : Odd d) (hu : 1<u) (co : u.Coprime d) (cj : j.Coprime d)
    (te : t%2=0) (ht : 1+t*q ≡ u [MOD d]) :
    word d t (1+t*q) j a = (entry a (q*j) (d,u):Bit) := by
  have even : (t+(1+t*q)+1)%2=0 := by
    have h0 : (t*q)%2=0 := by rw [Nat.mul_mod,te];simp
    omega
  have ht' : t*q ≡ u-1 [MOD d] := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1)
    rwa [show 1+(u-1)=u by omega]
  have eq : t*j ≡ (u-1)*(q*j) [MOD d] := by
    apply Nat.ModEq.trans _ (ht'.mul_right (q*j))
    rw [mul_assoc t q,← mul_assoc q]
    simpa using ((square ph dv).mul_right j).symm.mul_left t
  rw [word_rem od even,entry_rem od (by omega),rem_eq (eq.add_right a),
      rem_eq (ht.mul_right j)]
  rcases direction ph dv with H|H
  · have hj : q*j ≡ j [MOD d] := by simpa using H.mul_right j
    rw [rem_eq (hj.mul_left u),rem_eq hj]
  · have hj : j+q*j ≡ 0 [MOD d] := by
      simpa [add_mul,add_comm] using H.mul_right j
    have h2 : u*j+u*(q*j) ≡ 0 [MOD d] := by
      simpa [mul_add] using hj.mul_left u
    linear_combination opposite hd od (co.mul_left cj) h2 +
      opposite hd od cj hj - twice (rem d (u*(q*j))) - twice (rem d (q*j)) + twice 1

theorem periodic {i b : ℕ} (od : Odd d) (hu : 1<u)
    (h1 : j ≡ i [MOD d]) (h2 : a ≡ b [MOD d]) :
    (entry a j (d,u):Bit) = (entry b i (d,u):Bit) := by
  rw [entry_rem od (by omega),entry_rem od (by omega),
    rem_eq ((h1.mul_left (u-1)).add h2),rem_eq (h1.mul_left u),rem_eq h1,rem_eq h2]

theorem ends (hd : 1<d) (hu : 1<u) (co : u.Coprime d)
    (cj : j.Coprime d) (e : j=a ∨ j=a+1) :
    (entry a j (d,u):Bit) = 0 := by
  have E : (u-1)*j+j=u*j := by rw [← Nat.succ_mul, show (u-1).succ=u by omega]
  have f (x : ℕ) (hx : x%d ≠ 0) : (x-1)/d = x/d := by
    apply Nat.div_eq_of_lt_le
    · have := Nat.mod_add_div x d
      rw [mul_comm]
      omega
    · have := Nat.mod_add_div x d
      have := Nat.mod_lt x (by omega : 0<d)
      rw [Nat.add_mul,mul_comm (x/d),one_mul]
      omega
  unfold entry
  dsimp
  have e1 : ((u-1)*j+a)/d=u*j/d := by
    rcases e with h|h
    · rw [← h,E]
    · rw [show (u-1)*j+a=u*j-1 by omega, f _ (nonzero_res hd (co.mul_left cj))]
  have e2 : a/d=j/d := by
    rcases e with h|h
    · rw [h]
    · rw [show a=j-1 by omega, f _ (nonzero_res hd cj)]
  rw [e1,e2]
  simp only [Nat.cast_add,twice,zero_add]

def row (h q d u a j : ℕ) : Bit :=
  if j.Coprime h then (entry a (q*j) (d,u):Bit) else 0

def raw (h q d t j : ℕ) : Bit :=
  if j.Coprime h then
    let r := 1+t*q
    ↑(r*j/(d*q) + j/(d*q) + r*j/d + j/d : ℕ)
  else 0

theorem conversion (ph : Phase h q) (pq : 0<q) (hd : 1<d) (dv : d ∣ h)
    (od : Odd d) (hu : 1<u) (co : u.Coprime d)
    (te : t%2=0) (ht : 1+t*q ≡ u [MOD d]) (j : ℕ) :
    raw h q d t j = row h q d u (j/q) j := by
  unfold raw row
  split
  · rename_i hj
    have eq : (1+t*q)*j/(d*q) = (t*j+j/q)/d := by
      rw [mul_comm d,← Nat.div_div_eq_div_mul,
        show (1+t*q)*j=q*(t*j)+j by ring,Nat.mul_add_div pq]
    simp only [eq,show j/(d*q) = j/q/d by rw [Nat.div_div_eq_div_mul,mul_comm d]]
    rw [← orient ph hd dv od hu co (hj.of_dvd_right dv) te ht]
    unfold word
    congr 1
    omega
  · rfl

theorem full_period (f : ℕ → Bit) (step : ∀ j, f (j+h)=f j) (b c : ℕ) :
    ∑ i ∈ range (2*h*c), f (b+i) = 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ,sum_range_add,ih,zero_add,two_mul h,sum_range_add,← two_mul h]
    have eq : (fun i => f (b+(2*h*c+(h+i)))) =
        (fun i => f (b+(2*h*c+i))) := by
      funext i
      rw [show b+(2*h*c+(h+i))=b+(2*h*c+i)+h by omega,step]
    change (∑ i ∈ range h, f (b+(2*h*c+i))) + (∑ i ∈ range h, f (b+(2*h*c+(h+i))))=0
    rw [eq,twice]

theorem block (ph : Phase h q) (hd : 1<d) (dv : d ∣ h)
    (od : Odd d) (hu : 1<u) (co : u.Coprime d) (a : ℕ) :
    ∑ i ∈ range q, row h q d u a (q*a+i) = 0 := by
  have per (j : ℕ) : row h q d u a (j+h) = row h q d u a j := by
    unfold row
    simp only [Nat.coprime_add_self_left]
    split
    · apply periodic od hu _ (Nat.ModEq.refl _)
      have e : j+h ≡ j [MOD d] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_left j
      exact e.mul_left q
    · rfl
  have endpoint (b : ℕ) (e : b=a ∨ b=a+1) : row h q d u a (q*b) = 0 := by
    unfold row
    split
    · rename_i hj
      have cb := (hj.of_dvd_left (dvd_mul_left b q)).of_dvd_right dv
      have eq : q*(q*b) ≡ b [MOD d] := by simpa [mul_assoc] using (square ph dv).mul_right b
      rw [periodic od hu eq (Nat.ModEq.refl a)]
      exact ends hd hu co cb e
    · rfl
  rcases ph with ⟨c,hc⟩|⟨c,hc⟩
  · have eq := full_period _ per (q*a+1) c
    conv_lhs => arg 1; rw [hc]
    rw [sum_range_succ',add_zero,endpoint a (.inl rfl),add_zero]
    simpa only [add_assoc,add_comm 1] using eq
  · have eq := full_period _ per (q*a) c
    rw [← hc,sum_range_succ,← Nat.mul_succ,endpoint _ (.inr rfl),add_zero] at eq
    exact eq

def tailSet (h q k : ℕ) :=
  (range (k%q+1)).filter fun i => (q*(k/q)+i).Coprime h

def counts (h q k m j : ℕ) : Bit :=
  ↑(((tailSet h q k).filter fun i => (q*(q*(k/q)+i))%m=j).card)

theorem cut_sum (ph : Phase h q) (pq : 0<q) (hd : 1<d) (dv : d ∣ h)
    (od : Odd d) (hu : 1<u) (co : u.Coprime d)
    (te : t%2=0) (ht : 1+t*q ≡ u [MOD d]) (k : ℕ) :
    ∑ i ∈ range (k+1), raw h q d t i =
      ∑ i ∈ tailSet h q k, (entry (k/q) (q*(q*(k/q)+i)) (d,u):Bit) := by
  have part (a n : ℕ) (hn : n ≤ q) :
      ∑ i ∈ range n, raw h q d t (q*a+i) = ∑ i ∈ range n, row h q d u a (q*a+i) := by
    apply sum_congr rfl
    intro i hi
    have hlt := (mem_range.mp hi).trans_le hn
    rw [conversion ph pq hd dv od hu co te ht,Nat.mul_add_div pq,Nat.div_eq_of_lt hlt,add_zero]
  have all (a : ℕ) : ∑ i ∈ range (q*a), raw h q d t i = 0 := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.mul_succ,sum_range_add,ih,part _ _ le_rfl,block ph hd dv od hu co,zero_add]
  conv_lhs => arg 1; rw [show k+1=q*(k/q)+(k%q+1) by have := Nat.mod_add_div k q;omega]
  rw [sum_range_add,all,zero_add,part _ _ (Nat.mod_lt k pq),tailSet,sum_filter]
  rfl

theorem common_counts (ph : Phase h q) (pq : 0<q) (pm : 0<m) (mh : m ∣ h)
    (hd : 1<d) (dm : d ∣ m) (od : Odd d) (hu : 1<u) (co : u.Coprime d)
    (te : t%2=0) (ht : 1+t*q ≡ u [MOD d]) (k : ℕ) :
    ∑ i ∈ range (k+1), raw h q d t i =
      ∑ j ∈ range m, if j.gcd m = 1 then
        (entry ((k/q)%m) j (d,u):Bit) * counts h q k m j else 0 := by
  rw [cut_sum ph pq hd (dm.trans mh) od hu co te ht]
  let g (i : ℕ) := (q*(q*(k/q)+i))%m
  have hg : ∀ i ∈ tailSet h q k, g i ∈ range m := fun i _ => mem_range.mpr (Nat.mod_lt _ pm)
  have qc : q.Coprime m := by
    have h1 := (square ph mh).gcd_eq
    rw [Nat.gcd_one_left] at h1
    exact Nat.Coprime.of_dvd_left (dvd_mul_left q q) h1
  rw [← sum_fiberwise_of_maps_to hg]
  apply sum_congr rfl
  intro j hj
  split
  · rw [counts,mul_comm (_:Bit),← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    have e := (mem_filter.mp hi).2
    exact periodic od hu (Nat.ModEq.of_dvd dm (by
      change _ % m = j % m
      exact e.trans (Nat.mod_eq_of_lt (mem_range.mp hj)).symm))
      (Nat.ModEq.of_dvd dm (Nat.mod_mod _ _).symm)
  · rename_i hn
    apply sum_eq_zero
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hc := qc.mul_left (((mem_filter.mp hi).2).of_dvd_right mh)
    apply False.elim
    apply hn
    rw [← e]
    exact (show g i ≡ q*(q*(k/q)+i) [MOD m] from Nat.mod_mod _ _).gcd_eq.trans hc

#print axioms common_counts
end FirstPrimes.PairSpan
