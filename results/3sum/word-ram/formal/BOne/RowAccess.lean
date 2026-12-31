import BOne.SiteSeries

/-! Variable site queries addressed by two series of fixed-alphabet
symbols. No loop over candidate original keys is required per query. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 12288
set_option maxRecDepth 9200
open scoped Classical
namespace BOne.Window.Board
open Word3 Word3.Ram
variable {κ p m k w U cut : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}
variable {X : Type} {E : Context X} {π : X → Board T w U cut}
  (e : Embeds E (Grid T w U cut) π)
  (s : Side) (j : ℕ)

include e
theorem bank_at (a : (x : X) → (π x).r.Key)
    (l : NatFast E (fun x => (π x).r.slot (a x))) :
    NatFast E (fun x => (s.lookup (π x).r (a x) j).1) ∧
      Ram.Fast E (fun x => (s.lookup (π x).r (a x) j).2) := by
  have ctx := (back (T:=T) (w:=w) (U:=U) (cut:=cut) 3).chain e
  let i := fun x => (⟨(π x).r.slot (a x),(π x).r.slot_lt _⟩ : Fin (π x).r.bins)
  apply s.inspect ctx (i:=i) (ctx.nat (bank_fast s)) l _ j
  intro x D y r
  have h : Filled 3 (π x) D y := e.ready r
  exact ⟨((π x).segment s).2.trans
    ((Nat.le_add_right ..).trans ((π x).room.trans h.enter.space)),h.contents s s.before_three⟩

theorem row_at {z : (x : X) → (π x).r.Place}
    (a : Series E (N:=fun x => (π x).r.depth) (fun x => (z x).1))
    (b : Series E (N:=fun x => (π x).r.depth) (fun x => (z x).2)) :
    let v := fun x => (π x).r.row s j (z x)
    Series E (N:=fun x => (π x).r.depth) (fun x => (v x).1.1) ∧
    Series E (N:=fun x => (π x).r.depth) (fun x => (v x).1.2) ∧
      Ram.Fast E (fun x => (v x).2) := by
  intro v
  have ctx := (back (T:=T) (w:=w) (U:=U) (cut:=cut) 3).chain e
  let f := fun x => (π x).r.decode (z x)
  obtain ⟨h,q⟩ := location (z:=z) ctx a b
  obtain ⟨u,w'⟩ := bank_at e s j f h
  obtain ⟨ui,uc⟩ := paint_word ctx u (fun _ => s.shade_ok _ _ _)
  exact ⟨ui,uc,Ram.Fast.ite q w' (Ram.Fast.const E 0)⟩

end BOne.Window.Board
namespace BOne.Emitter
open Word3 Word3.Ram BOne.Size BOne.Seven
variable {p m : ℕ} [Fact p.Prime] {X : Type} {C : Context X} {s : X → ℕ}

abbrev PairSite (p m n : ℕ) := Site (GridHigh p m n) (GridSite p m n)

/-- The accessor for the three carriers, including both signed weights.
The clock is polynomial in the word's bit count, uniformly in the site. -/
structure Readable (C : Context X) (p m : ℕ) [Fact p.Prime] (s : X → ℕ)
    (D : (x : X) → Seven.Data p m (s x)) : Prop where
  length : Width C s
  fields : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ z : (y : Y) → PairSite p m (s (π y)),
    Series E (N:=s ∘ π) (fun y => (z y).1) →
    Series E (N:=s ∘ π) (fun y => (z y).2) →
    let v := fun y => D (π y)
    Series E (N:=s ∘ π) (fun y => ((v y).F (z y)).1) ∧
    Series E (N:=s ∘ π) (fun y => ((v y).F (z y)).2) ∧
    Series E (N:=s ∘ π) (fun y => ((v y).G (z y)).1) ∧
    Series E (N:=s ∘ π) (fun y => ((v y).G (z y)).2) ∧
    Series E (N:=s ∘ π) (fun y => ((v y).D (z y)).1) ∧
    Series E (N:=s ∘ π) (fun y => ((v y).D (z y)).2) ∧
    Ram.Fast E (fun y => (v y).A (z y)) ∧ Ram.Fast E (fun y => (v y).B (z y))

open BOne.Window
variable {κ k w U cut : ℕ} {T : Setup.Rig κ p m k}

theorem packed (i j t : ℕ) :
    Readable (Board.Grid T w U cut) p m (fun b => b.r.depth) (fun b => b.r.layer i j t) := by
  refine ⟨Board.repeatCount.pull (Board.back 3),?_⟩
  intro Y E π e z a b
  obtain ⟨aa,ab,av⟩ := Board.row_at e .lhs i (z:=z) a b
  obtain ⟨ba,bb,bv⟩ := Board.row_at e .rhs j (z:=z) a b
  obtain ⟨ca,cb,_⟩ := Board.row_at e .dst t (z:=z) a b
  exact ⟨aa,ab,ba,bb,ca,cb,av,bv⟩

end BOne.Emitter
