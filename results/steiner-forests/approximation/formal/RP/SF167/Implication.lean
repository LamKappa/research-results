import RP.SF167.Closure
import RP.SF167.Codec
import RP.SF167.Lattice
namespace R67.Closure
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {a : X → X → Prop} {w : X → ℚ}


/-- Skew flow, integer heights and current excess. Only the underlying
alphabet participates. No array on all possible signatures is needed. -/
abbrev State (X : Type) := (X → ℕ) × (X × X → ℚ) × (X → ℚ)
def start (w : X → ℚ) : State X := (fun _ => 0,fun _ => 0,w)
def top (X : Type) [Fintype X] := Fintype.card X + 1
def size (X : Type) [Fintype X] := Fintype.card X*top X

def stepTo (a : X → X → Prop) (s : State X) (x y : X) :=
  a x y ∨ s.2.1 (x,y)<0
def down (a : X → X → Prop) (s : State X) (x y : X) :=
  stepTo a s x y ∧ s.1 y < s.1 x
def can (s : State X) (x : X) := 0<s.2.2 x ∧ s.1 x<top X
def active (s : State X) := univ.filter (can s)
def moves (a : X → X → Prop) (s : State X) (x : X) := univ.filter (down a s x)
def amount (a : X → X → Prop) (s : State X) (x y : X) :=
  if a x y then s.2.2 x else min (s.2.2 x) (-s.2.1 (x,y))
def tag (p : Prop) (z : ℚ) := if p then z else 0
def send (s : State X) (x y : X) (d : ℚ) : State X :=
  (s.1,fun p => s.2.1 p + tag (p=(x,y)) d - tag (p=(y,x)) d,
    fun z => s.2.2 z - tag (z=x) d + tag (z=y) d)
def up (s : State X) (x : X) : State X :=
  (fun u => if u=x then s.1 u+1 else s.1 u,s.2)
def action (a : X → X → Prop) (s : State X) (x : X) (y : Option X) :=
  match y with
  | none => up s x
  | some z => send s x z (amount a s x z)
def go [QCode X] (a : X → X → Prop) (s : State X) :=
  match (active s).serial.head? with
  | none => s
  | some x => action a s x (moves a s x).serial.head?

structure Legal (a : X → X → Prop) (w : X → ℚ) (s : State X) : Prop where
  skew : ∀ x y,s.2.1 (x,y) = -s.2.1 (y,x)
  cap : ∀ x y,¬a x y → s.2.1 (x,y) ≤ 0
  excess : ∀ x,s.2.2 x = w x - ∑ y,s.2.1 (x,y)
  height : ∀ x y,stepTo a s x y → s.1 x ≤ s.1 y+1
  sink : ∀ x,s.2.2 x < 0 → s.1 x=0
  limit : ∀ x,s.1 x ≤ top X

variable {s : State X} {u v x y : X}
omit [DecidableEq X] in
theorem initial (a : X → X → Prop) (w : X → ℚ) : Legal a w (start w) :=
  ⟨by simp [start],by simp [start],by simp [start],by simp [start],
    by simp [start],by simp [start]⟩

omit [Fintype X] [DecidableEq X] in
theorem range (hc : 0<s.2.2 x) (hd : down a s x y) :
    0 < amount a s x y ∧ amount a s x y ≤ s.2.2 x ∧
    (¬a x y → amount a s x y≤ -s.2.1 (x,y)) ∧
    (amount a s x y < s.2.2 x → ¬a x y ∧ amount a s x y= -s.2.1 (x,y)) := by
  unfold amount
  split
  next ha => exact ⟨hc,le_rfl,fun h => (h ha).elim,fun h => (lt_irrefl _ h).elim⟩
  next hn =>
    refine ⟨lt_min hc (neg_pos.mpr (hd.1.resolve_left hn)),min_le_left _ _,
      fun _ => min_le_right _ _,fun h => ⟨hn,min_eq_right ?_⟩⟩
    exact le_of_not_gt fun he => h.ne (min_eq_left he.le)

omit [DecidableEq X] in
theorem circulated (x y u : X) (d : ℚ) :
    ∑ v,tag ((u,v)=(x,y)) d = tag (u=x) d := by
  by_cases hx : u=x
  · simp [tag,hx]
  simp [tag,hx]

theorem rises (h : Legal a w s) (hc : can s x)
    (hn : ∀ y,¬down a s x y) : Legal a w (up s x) := by
  refine ⟨h.skew,h.cap,h.excess,?_,?_,?_⟩
  · intro u v h₀
    change stepTo a s u v at h₀
    have he := h.height u v h₀
    dsimp only [up]
    by_cases hu : u=x
    · subst u
      have hh : s.1 x ≤ s.1 v := le_of_not_gt fun hv => hn v ⟨h₀,hv⟩
      split_ifs <;> omega
    split_ifs <;> omega
  · intro u hu
    change s.2.2 u<0 at hu
    have he : u≠x := fun hx => (hx ▸ hu : s.2.2 x<0).not_ge hc.1.le
    dsimp only [up]
    rw [ite_eq_right he]
    exact h.sink _ hu
  intro u
  dsimp only [up]
  split
  next hu => subst u;exact hc.2
  exact h.limit _

end
end R67.Closure
