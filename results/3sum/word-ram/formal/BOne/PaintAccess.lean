import BOne.DenseLayout
import BOne.Assignment
import BOne.AllLayers

/-! The access interface after selection of the two shifts.
Both maps have to be evaluated by actual RAM code on every query. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}

theorem Readable.pull (h : Readable B p m s D) (e : Embeds G B π) :
    Readable G p m (s ∘ π) (fun y => D (π y)) :=
  ⟨h.length.pull e,fun i => h.fields (e.chain i)⟩

structure FrontMap (B : Context X) (p m : ℕ) [Fact p.Prime] (s : X → ℕ)
    (P : (x : X) → Certificate.Dye p m (s x)) : Prop where
  offset : Series B (N:=s) (fun x => (P x).offset)
  linear : ∀ {Y : Type} {G : Context Y} {π : Y → X}, Embeds G B π →
    ∀ z : (y : Y) → PairSite p m (s (π y)),
    Series G (N:=s ∘ π) (fun y => (z y).1) →
    Series G (N:=s ∘ π) (fun y => (z y).2) →
    Series G (N:=s ∘ π) (fun y => (P (π y)).linear (z y))

structure Marked (B : Context X) (p m : ℕ) [Fact p.Prime] (s : X → ℕ)
    (P : (x : X) → Certificate.Dye p m (s x)) : Prop extends FrontMap B p m s P where
  last : ∀ {Y : Type} {G : Context Y} {π : Y → X}, Embeds G B π →
    ∀ z : (y : Y) → Certificate.PointAxis p m (s (π y)),
    Series G (N:=s ∘ π) (fun y => points _ (z y)) →
    Series G (N:=s ∘ π) (fun y => (P (π y)).last (z y))

theorem FrontMap.pull (h : FrontMap B p m s P) (e : Embeds G B π) :
    FrontMap G p m (s ∘ π) (fun y => P (π y)) :=
  ⟨h.offset.pull e,fun i => h.linear (e.chain i)⟩

theorem Marked.pull (h : Marked B p m s P) (e : Embeds G B π) :
    Marked G p m (s ∘ π) (fun y => P (π y)) :=
  ⟨h.toFrontMap.pull e,fun i => h.last (e.chain i)⟩

omit hp in
theorem zeros {A : Type} [Zero A] (B : Context X) (s : X → ℕ) :
    Series B (N:=s) (fun _ => (0:Fin _ → A)) :=
  ⟨fun _ _ _ => Static.const _ 0⟩

variable {z : (x : X) → PairSite p m (s x)}
    {j : (x : X) → GridHigh p m (s x)}

theorem color_at (h : Readable B p m s D) (k : FrontMap B p m s P)
    (a : Series B (N:=s) (fun x => (z x).1)) (b : Series B (N:=s) (fun x => (z x).2)) :
    Series B (N:=s) (fun x => (D x).a (P x) (z x)) ∧
    Series B (N:=s) (fun x => (D x).b (P x) (z x)) ∧
    Series B (N:=s) (fun x => (D x).c (P x) (z x)) := by
  obtain ⟨f,_,g,_,d,_⟩ := h.fields B.self z a b
  have r := k.linear B.self z a b
  exact ⟨f.zip r (·+·),(g.zip r (·+·)).zip k.offset (·+·),(d.zip r (·+·)).zip k.offset (·+·)⟩

theorem request_at (h : Readable B p m s D) (k : Marked B p m s P)
    (a : Series B (N:=s) (fun x => (z x).1)) (b : Series B (N:=s) (fun x => (z x).2))
    (c : Series B (N:=s) j) :
    let q := fun x => (D x).request (P x) (z x) (j x)
    Series B (N:=s) (fun x => points _ (q x)) ∧
    Series B (N:=s) (fun x => (D x).field (P x) (q x)) := by
  intro q
  have v := (color_at (z:=z) h k.toFrontMap a b).2.2
  have p₁ := ((a.pair b).pair v).pair c
  have p₂ := k.last B.self q p₁
  have d := (h.fields B.self z a b).2.2.2.2.2.1
  exact ⟨p₁,d.zip p₂ (·+·)⟩

end BOne.Emitter
