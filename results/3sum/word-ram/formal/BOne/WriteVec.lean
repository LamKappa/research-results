import Word3.Fill

/-! Contiguous outputs with a private contiguous work band. The
budget and size are logical bounds, never instructions. The output
starts at the first word of the band. Reuse is allowed immediately
after the consumer of a vector returns. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y Z : Type} {C : Context X} {E : Context Y} {H : Context Z}
  {B N M S T U R : X → ℕ} {f : (x : X) → Fin (N x) → ℤ}
  {π : Y → X} {ρ : Z → Y}

def Done (C : Context X) (B S : X → ℕ) {N : X → ℕ}
    (f : (x : X) → Fin (N x) → ℤ) : Goal X :=
  fun x D m y => C.ready x D y ∧ Fill.Frame C B S x m y ∧ Fill.Installed y (B x) (f x)

def Part (C : Context X) (B S T : X → ℕ) {N : X → ℕ}
    (f : (x : X) → Fin (N x) → ℤ) : Prop :=
  NatFast C B → Fill.Free C B S → Does C T (Done C B S f)

/-- Context polymorphism includes enclosing loop registers and all
live arrays. The code may use the full workspace bound S. -/
def Can (C : Context X) (S T : X → ℕ) {N : X → ℕ}
    (f : (x : X) → Fin (N x) → ℤ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ {B : Y → ℕ}, Part E B (S ∘ π) (T ∘ π) (N:=N ∘ π) (fun y => f (π y))

def Small (C : Context X) {N : X → ℕ} (f : (x : X) → Fin (N x) → ℤ) : Prop :=
  ∃ d, ∀ x i, (f x i).natAbs ≤ (C.n x+2)^d

theorem Can.at_base (h : Can C S T f) (b : NatFast C B) (r : Fill.Free C B S) :
    Does C T (Done C B S f) := h C.self b r

theorem Can.pull (h : Can C S T f) (e : Embeds E C π) :
    Can E (S ∘ π) (T ∘ π) (N:=N ∘ π) (fun y => f (π y)) :=
  fun ⦃_ _ _⦄ i => h (e.chain i)

theorem Small.pull (h : Small C f) (e : Embeds E C π) :
    Small E (N:=N ∘ π) (fun y => f (π y)) := by
  obtain ⟨d,g⟩ := h
  exact ⟨d,fun y i => by rw [e.n];exact g _ i⟩

theorem sub (h : Fill.Free C B S) (lo : ∀ x, B x ≤ T x)
    (hi : ∀ x, T x+U x ≤ B x+S x) : Fill.Free C T U := by
  constructor
  · intro x D m r
    exact ⟨(h.place r).1.trans (lo x),(hi x).trans (h.place r).2⟩
  · intro x D m y r g
    exact h.keep r (g.expand (lo x) (hi x))

theorem ready {x : X} {D : Device} {m y : Store}
    (u : Fill.Free C B S) (h : C.ready x D m) (f : Fill.Frame C B S x m y) :
    C.ready x D y := by
  let q := fun i => if i < B x ∨ B x+S x ≤ i then m i else y i
  have g : Keep m q (B x) (B x+S x) := fun i hi => ite_eq_left hi
  refine C.stable (u.keep h g) ?_
  intro i hi
  dsimp only [q];split
  · exact f _ hi ‹_›
  · rfl

theorem Can.enlarge (h : Can C S T f) (hs : ∀ x, S x ≤ U x) (ht : ∀ x, T x ≤ R x) :
    Can C U R f := by
  intro Y E π e b hb room
  have r := sub room (T:=b) (U:=S ∘ π) (fun _ => le_rfl)
    (fun _ => Nat.add_le_add_left (hs _) _)
  apply ((h e hb r).widen (N:=R ∘ π) (fun _ => ht _)).imp
  intro x D m y _ u
  exact ⟨u.1,fun i hi ho => u.2.1 i hi (ho.imp_right
    (fun a => (Nat.add_le_add_left (hs _) _).trans a)),u.2.2⟩

theorem pointwise (hn : NatFast C N) (h : Fill.Local C N f) : Can C N N f := by
  intro Y E π e b hb room
  exact Fill.start room hb (e.nat hn) fun i => h (e.chain i)

theorem linear (hn : NatFast C N)
    (h : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
      ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
        Linear E (T ∘ π) (fun y => f (π y) (j y))) :
    Can C N (fun x => N x*(T x+1)) f := by
  intro Y E π e b hb room
  let v := fun y => f (π y)
  exact Fill.generate (L:=T ∘ π) room hb (e.nat hn) (h (e.chain (Fill.inside room v))
    (fun j => j.1.2) ((Fill.tour room v).index (e.nat hn).word))

end BOne.Arrays
