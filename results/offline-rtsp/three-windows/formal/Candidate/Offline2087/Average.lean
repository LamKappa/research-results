import Candidate.Offline2087.Close

/-! A finite common shift. Integrals in this module are finite sums on intervals
cut out by the supplied rational break points. Only the analysis uses this law. -/
namespace Offline2087.Price

abbrev Sample := Rat → Rat
def clamp (s : Rat) := if 0 ≤ s ∧ s < 1 then s else 0
def toss (x s : Rat) : Rat := if clamp s < x then 1 else 0

structure Integral (a b : Rat) (cuts : List Rat) where
  eval : Sample → Rat
  value : ∀ x, eval (fun _ => x) = (b-a)*x
  add : ∀ (f g : Sample), eval (fun s => f s+g s) = eval f + eval g
  scale : ∀ c (f : Sample), eval (fun s => c*f s) = c*eval f
  mono : ∀ {f g : Sample}, (∀ s, a ≤ s → s < b → f s ≤ g s) → eval f ≤ eval g
  hit : ∀ x ∈ cuts, eval (toss x) = max a (min b x) - a

theorem Integral.identical {a b : Rat} {cuts : List Rat} (L : Integral a b cuts)
    {f g : Sample} (u : ∀ s, a ≤ s → s < b → f s = g s) : L.eval f = L.eval g :=
  Rat.le_antisymm (L.mono fun s h k => by rw [u s h k]; exact Rat.le_refl)
    (L.mono fun s h k => by rw [u s h k]; exact Rat.le_refl)

noncomputable def integrate (cuts : List Rat) (a b : Rat) (ha : 0 ≤ a) (hb : b ≤ 1) (ab : a ≤ b) :
    Integral a b cuts := by
  induction cuts generalizing a b with
  | nil =>
    refine ⟨fun f => (b-a)*f a, fun _ => rfl,?_,?_,?_,by simp⟩
    · intros;grind
    · intros;grind
    · intro f g e
      by_cases lt : a < b
      · exact Rat.mul_le_mul_of_nonneg_left (e a Rat.le_refl lt) (by grind)
      · grind
  | cons x l ih =>
    let m := max a (min b x)
    have l₁ : a ≤ m := by unfold m;grind
    have r₁ : m ≤ b := by unfold m;grind
    let L := ih a m ha (by grind) l₁
    let R := ih m b (by grind) hb r₁
    refine ⟨fun f => L.eval f + R.eval f, ?_,?_,?_,?_,?_⟩
    · intro t;rw [L.value,R.value];grind
    · intro f g;rw [L.add,R.add];grind
    · intro c f;rw [L.scale,R.scale];grind
    · intro f g h
      have ll := L.mono (f:=f) (g:=g) (fun s u v => h s u (by grind))
      have rr := R.mono (f:=f) (g:=g) (fun s u v => h s (by grind) v)
      grind
    · intro y hy
      rcases List.mem_cons.mp hy with eq | h
      · subst x
        have lft : L.eval (toss y) = L.eval (fun _ => 1) := by
          apply L.identical;intro s k e;unfold toss clamp;unfold m at *;grind
        have rgt : R.eval (toss y) = R.eval (fun _ => 0) := by
          apply R.identical;intro s k e;unfold toss clamp;unfold m at *;grind
        rw [lft,rgt,L.value,R.value];unfold m;grind
      · rw [L.hit y h,R.hit y h];grind

structure Law where
  mean : Sample → Rat
  const : ∀ x, mean (fun _ => x) = x
  add : ∀ (f g : Sample), mean (fun s => f s+g s) = mean f + mean g
  scale : ∀ c (f : Sample), mean (fun s => c*f s) = c*mean f
  mono : ∀ {f g : Sample}, (∀ s, f s ≤ g s) → mean f ≤ mean g

noncomputable def shift (cuts : List Rat) : Law :=
  let I := integrate cuts 0 1 (by grind) (by grind) (by grind)
  ⟨I.eval,fun x => by rw [I.value];grind, I.add, I.scale, fun h => I.mono fun s _ _ => h s⟩

theorem shift_exact (cuts : List Rat) {x : Rat} (m : x ∈ cuts) (p : 0 ≤ x) (q : x ≤ 1) :
    (shift cuts).mean (toss x) = x := by
  have h := (integrate cuts 0 1 (by grind) (by grind) (by grind)).hit x m
  change (integrate cuts 0 1 _ _ _).eval (toss x) = x
  rw [h];grind

namespace Law
variable (e : Law)

theorem same {f g : Sample} (h : ∀ s, f s=g s) : e.mean f = e.mean g :=
  congrArg e.mean (funext h)

theorem right (f : Sample) (c : Rat) :
    e.mean (fun s => f s*c) = e.mean f * c := by
  rw [e.same (g:=fun s => c*f s) (fun _ => Rat.mul_comm ..),e.scale,Rat.mul_comm]

theorem sub (f g : Sample) : e.mean (fun s => f s-g s) = e.mean f - e.mean g := by
  rw [e.same (g:=fun s => f s + (-1)*g s) (fun _ => by grind),e.add,e.scale];grind

theorem lo {f : Sample} {x : Rat} (h : ∀ s, x ≤ f s) : x ≤ e.mean f :=
  by have a := e.mono (f:=fun _ => x) (g:=f) h; rwa [e.const] at a
theorem hi {f : Sample} {x : Rat} (h : ∀ s, f s ≤ x) : e.mean f ≤ x :=
  by have a := e.mono (f:=f) (g:=fun _ => x) h; rwa [e.const] at a

/-- Chebyshev's sum inequality. There is no independence assumption. -/
theorem alike (f g : Sample)
    (h : ∀ s t, 0 ≤ (f s-f t)*(g s-g t)) :
    e.mean f * e.mean g ≤ e.mean (fun s => f s*g s) := by
  let v := e.mean (fun s => f s*g s)
  have h₁ (s : Rat) : 0 ≤ f s*g s - f s*e.mean g - e.mean f*g s + v := by
    have t := e.lo (f:=fun t => f s*g s - f s*g t - f t*g s + f t*g t)
      (x:=0) (fun t => by have := h s t; grind)
    rw [e.add,e.sub,e.sub,e.const,e.scale,e.right] at t
    exact t
  have h₂ := e.lo h₁
  rw [e.add,e.sub,e.sub,e.right,e.scale,e.const] at h₂
  unfold v at h₂
  grind

theorem productLower (f g : Sample) (a b : Rat)
    (h : ∀ s, 0 ≤ (f s-a)*(g s-b)) :
    e.mean f * e.mean g - e.mean (fun s => f s*g s) ≤ (e.mean f-a)*(e.mean g-b) := by
  have u := e.lo (f:=fun s => f s*g s-f s*b-a*g s+a*b)
    (x:=0) (fun s => by have := h s;grind)
  rw [e.add,e.sub,e.sub,e.right,e.scale,e.const] at u
  grind

theorem rectangle (p q x y : Rat) (pp : 0 < p) (pq : 0 < q)
    (px : 0 ≤ x) (py : 0 ≤ y) (h : x*q+y*p ≤ p*q) : 4*x*y ≤ p*q := by
  have l := Rat.mul_nonneg px (Rat.le_of_lt pq)
  have r := Rat.mul_nonneg py (Rat.le_of_lt pp)
  have b := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ x*q+y*p by grind)
  have c := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos pp pq))
  have sq := Tail.nonneg_sq (x*q-y*p)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos pp pq)
  grind

theorem gruss (f g : Sample) (a b p q : Rat)
    (hf : ∀ s, a ≤ f s ∧ f s ≤ a+p) (hg : ∀ s, b ≤ g s ∧ g s ≤ b+q) :
    4*(e.mean f * e.mean g - e.mean (fun s => f s*g s)) ≤ p*q := by
  have f₀ := e.lo (f:=f) (fun s => (hf s).1)
  have f₁ := e.hi (f:=f) (fun s => (hf s).2)
  have g₀ := e.lo (f:=g) (fun s => (hg s).1)
  have g₁ := e.hi (f:=g) (fun s => (hg s).2)
  have one := e.productLower f g a b (fun s =>
    Rat.mul_nonneg (by have := hf s;grind) (by have := hg s;grind))
  have two := e.productLower f g (a+p) (b+q) (fun s => by
    have t := Rat.mul_nonneg (show 0 ≤ a+p-f s by have := hf s;grind)
      (show 0 ≤ b+q-g s by have := hg s;grind)
    grind)
  by_cases pp : 0 < p
  · by_cases pq : 0 < q
    · by_cases h : (e.mean f-a)*q+(e.mean g-b)*p ≤ p*q
      · have := rectangle p q (e.mean f-a) (e.mean g-b) pp pq (by grind) (by grind) h
        grind
      · have := rectangle p q (a+p-e.mean f) (b+q-e.mean g) pp pq (by grind)
          (by grind) (by grind)
        grind
    · have qq : q=0 := by grind
      have gg : e.mean g=b := by grind
      rw [gg,Rat.sub_self,Rat.mul_zero] at one
      rw [gg,qq,Rat.mul_zero]
      grind
  · have pp : p=0 := by grind
    have ff : e.mean f=a := by grind
    rw [ff,Rat.sub_self,Rat.zero_mul] at one
    rw [ff,pp,Rat.zero_mul]
    grind

end Law
end Offline2087.Price
