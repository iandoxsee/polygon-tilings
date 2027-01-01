import Std
/-! Interpolation with geometric terms over any field. -/
open Lean.Grind
namespace JointBound
variable {K : Type} [Field K]

/-- Degree strictly below n, in divided difference form. -/
def Low : Nat → (K → K) → Prop
  | 0, f => ∀ x, f x = 0
  | n+1, f => ∀ a, ∃ g, Low n g ∧ ∀ x, f x = f a + (x-a)*g x

theorem low_zero (n : Nat) : Low n (fun _ : K => (0:K)) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun _ => ⟨_,ih,by intro x; grind⟩

theorem submul {n : Nat} {f g : K → K} (u : Low n f) (v : Low n g) (c : K) :
    Low n (fun x => f x - c*g x) := by
  induction n generalizing f g with
  | zero =>
    intro x
    dsimp only; rw [u x,v x]
    grind
  | succ n ih =>
    intro a
    obtain ⟨s,hs,e⟩ := u a
    obtain ⟨t,ht,d⟩ := v a
    exact ⟨_,ih hs ht,fun x => by dsimp only; rw [e x,d x]; grind⟩

theorem horner {n : Nat} {f : K → K} (h : Low n f) (c : K) :
    Low (n+1) (fun x => c + x*f x) := by
  induction n generalizing f c with
  | zero =>
    intro a
    refine ⟨_,low_zero 0,?_⟩
    intro x
    dsimp only; rw [h x,h a]; grind
  | succ n ih =>
    intro a
    obtain ⟨s,hs,e⟩ := h a
    exact ⟨_,ih hs (f a),fun x => by dsimp only; rw [e x];grind⟩

theorem roots {n : Nat} {f : K → K} {xs : List K}
    (h : Low n f) (nd : xs.Nodup) (sz : n ≤ xs.length)
    (z : ∀ x ∈ xs, f x = 0) : ∀ x, f x = 0 := by
  induction n generalizing xs f with
  | zero => exact h
  | succ n ih =>
    cases xs with
    | nil => simp at sz
    | cons a xs =>
      obtain ⟨g,hg,eq⟩ := h a
      obtain ⟨na,nod⟩ := List.nodup_cons.mp nd
      have ha := z a (by simp)
      have zero : ∀ x ∈ xs, g x = 0 := by
        intro x hx
        have b := z x (by simp [hx])
        have ne : x ≠ a := fun e => na (e ▸ hx)
        rw [eq,ha] at b
        grind
      have he := ih hg nod (by simpa using sz) zero
      intro x
      rw [eq,ha,he]
      grind

abbrev Seq (K : Type) := Nat → K
def step (c : K) (f : Seq K) : Seq K := fun i => f (i+1)-c*f i
def kill : List K → Seq K → Seq K
  | [], f => f
  | c::cs, f => kill cs (step c f)

def Fits : List K → Seq K → Prop
  | [], f => ∀ i, f i = 0
  | c::cs, f => ∃ u v : Seq K, (∀ i, f i = u i + v i) ∧
      (∀ i, u (i+1) = c*u i) ∧ Fits cs v

theorem stable {cs : List K} {f : Seq K} (h : Fits cs f) (a : K) :
    Fits cs (step a f) := by
  induction cs generalizing f with
  | nil =>
    intro i
    rw [step,h (i+1),h i]; grind
  | cons c cs ih =>
    obtain ⟨u,v,eq,hu,hv⟩ := h
    refine ⟨step a u,step a v,?_,?_,ih hv⟩
    · intro i; unfold step; rw [eq (i+1),eq i];grind
    intro i
    unfold step; rw [hu (i+1),hu i]; grind

theorem annihilate {cs : List K} {f : Seq K} (h : Fits cs f) :
    ∀ i, kill cs f i = 0 := by
  induction cs generalizing f with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨u,v,eq,hu,hv⟩ := h
    have e : step c f = step c v := by
      funext i; unfold step; rw [eq (i+1),eq i,hu]; grind
    rw [kill,e]
    exact ih (stable hv _)

theorem same {cs : List K} {f g : Seq K}
    (h : ∀ i, i ≤ cs.length → f i = g i) : kill cs f 0 = kill cs g 0 := by
  induction cs generalizing f g with
  | nil => exact h 0 (Nat.zero_le _)
  | cons c cs ih =>
    simp only [List.length_cons] at h
    apply ih
    intro i hi; unfold step
    rw [h (i+1) (by omega),h i (by omega)]

theorem different {cs : List K} {f g : Seq K} (unit : ∀ t ∈ cs, t ≠ 0)
    (ne : f 0 ≠ g 0) (eq : ∀ i, 0<i → i ≤ cs.length → f i = g i) :
    kill cs f 0 ≠ kill cs g 0 := by
  induction cs generalizing f g with
  | nil => exact ne
  | cons c cs ih =>
    simp only [List.length_cons] at eq
    apply ih (fun t ht => unit t (by simp [ht]))
    · unfold step
      rw [eq 1 (by decide) (by omega)]
      have := unit c (by simp)
      grind
    intro i lo hi; unfold step
    rw [eq (i+1) (by omega) (by omega),eq i lo (by omega)]

theorem degree {cs : List K} {f : K → Seq K} {d : Nat}
    (h : ∀ i, i ≤ cs.length → Low d (fun x => f x i)) :
    Low d (fun x => kill cs (f x) 0) := by
  induction cs generalizing f with
  | nil => exact h 0 (by simp)
  | cons c cs ih =>
    simp only [List.length_cons] at h
    exact ih (f:=fun x => step c (f x))
      (fun i hi => submul (h (i+1) (by omega)) (h i (by omega)) c)

/-- If the constant terms fit a geometric model except at the first
coordinate, interpolation bounds the number of full fits. -/
theorem obstruction {cs : List K} {f : K → Seq K} {d : Nat} {xs : List K}
    (unit : ∀ t ∈ cs, t ≠ 0) (nd : xs.Nodup)
    (h : ∀ i, i ≤ cs.length → Low d (fun x => f x i))
    (fits : ∀ x ∈ xs, ∃ u, Fits cs u ∧ ∀ i, i ≤ cs.length → f x i = u i)
    {v : Seq K} (model : Fits cs v) (gap : f 0 0 ≠ v 0)
    (rest : ∀ i, 0<i → i ≤ cs.length → f 0 i = v i) :
    xs.length < d := by
  have neq := different unit gap rest
  rw [annihilate model] at neq
  apply Nat.lt_of_not_ge
  intro size
  apply neq
  apply roots (degree h) nd size
  intro x hx
  obtain ⟨u,hu,e⟩ := fits x hx
  exact (same (cs:=cs) e).trans (annihilate hu 0)


theorem mono {u v : Nat} {f : K → K} (h : Low u f) (le : u ≤ v) : Low v f := by
  induction u generalizing v f with
  | zero =>
    have t : f = (fun _ => 0) := funext h
    rw [t]
    exact low_zero v
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      intro a
      obtain ⟨g,b,e⟩ := h a
      exact ⟨g,ih b (by omega),e⟩

theorem prod {u v : Nat} {f g : K → K} (hf : Low (u+1) f) (hg : Low (v+1) g) :
    Low (u+v+1) (fun x => f x * g x) := by
  induction u generalizing f with
  | zero =>
    obtain ⟨r,b,e⟩ := hf 0
    have h := submul (low_zero (K:=K) (v+1)) hg (-f 0)
    rw [Nat.zero_add]
    have t : (fun x => f x*g x) = (fun x => 0 - -f 0*g x) := by
      funext x; rw [e x,b x];grind
    rwa [t]
  | succ u ih =>
    obtain ⟨r,b,e⟩ := hf 0
    have h := submul (horner (ih b) 0) (mono hg (by omega)) (-f 0)
    have t : (fun x => f x*g x) = (fun x => 0+x*(r x*g x) - -f 0*g x) := by
      funext x; rw [e x];grind
    rwa [t,show u+1+v+1=u+v+1+1 by omega]

/-- The exceptional constant on a squarefree odd part. -/
theorem twoRows {u v E D : Nat} {f g : K → K} {xs : List K}
    (hf : Low (u+1) f) (hg : Low (v+1) g) (nd : xs.Nodup) (ne : f 0 ≠ 0)
    (eq : ∀ x ∈ xs, f x*f x = x*(g x*g x))
    (a : E*u < 2*D) (b : E*(2*v+1) < 4*D) :
    E*xs.length < 4*D := by
  let n := max (u+u+1) (v+v+2)
  have h := submul (mono (prod hf hf) (Nat.le_max_left _ (v+v+2)))
    (mono (horner (prod hg hg) 0) (Nat.le_max_right _ _)) 1
  have size : xs.length < n := by
    apply Nat.lt_of_not_ge; intro le
    have hz := roots h nd le (by intro x hx; rw [eq x hx]; grind) 0
    grind
  have split : xs.length ≤ u+u ∨ xs.length ≤ 2*v+1 := by unfold n at size;omega
  rcases split with r|r
  · have := Nat.mul_le_mul_left E r
    rw [Nat.mul_add] at this
    omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left E r) b

/-- s+1 is the number of terms produced by wrapping 1-2mD modulo E. -/
theorem joint {cs : List K} {f : K → Seq K} {s E D : Nat} {xs : List K}
    (unit : ∀ t ∈ cs, t ≠ 0) (nd : xs.Nodup)
    (h : ∀ i, i ≤ cs.length → Low (s+1) (fun x => f x i))
    (fits : ∀ x ∈ xs, ∃ u, Fits cs u ∧ ∀ i, i ≤ cs.length → f x i = u i)
    {v : Seq K} (model : Fits cs v) (gap : f 0 0 ≠ v 0)
    (rest : ∀ i, 0<i → i ≤ cs.length → f 0 i = v i)
    (wrap : E*s < 2*cs.length*D) :
    E*xs.length < 2*cs.length*D := by
  have t := obstruction unit nd h fits model gap rest
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left E (by omega)) wrap

#print axioms joint
#print axioms twoRows

#print axioms obstruction
end JointBound
