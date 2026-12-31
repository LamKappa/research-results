import BOne.JoinCost

/-! Each visit to a retained observation calls all positions.
Unretained observations incur just the cost of checking the guard. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)
variable {X Y : Type} {B : Context X} {G : Context Y} {π : Y → X} {s : X → ℕ}
    {D : (x : X) → Seven.Data p m (s x)} {P : (x : X) → Certificate.Dye p m (s x)}
    {d : (x : X) → ShiftWord p m J (s x)} {t : (x : X) → Tag p m (s x)}
variable {M : X → ℕ} {R : (x : X) → Task T (s x) (M x)}

structure Executes (B : Context X) (s M : X → ℕ)
    (D : (x : X) → Seven.Data p m (s x)) (P : (x : X) → Certificate.Dye p m (s x))
    (R : (x : X) → Task T (s x) (M x)) : Prop where
  input : Readable B p m s D
  paint : Marked B p m s P
  width : NatFast B M
  visit : ∀ {Y : Type} {G : Context Y} {π : Y → X}, Embeds G B π →
    ∀ {d : (y : Y) → ShiftWord p m J (s (π y))} {t : (y : Y) → Tag p m (s (π y))}
      {v : (y : Y) → Seen T (d y) (t y)} {j : (y : Y) → GridSite p m (s (π y))},
      Installed T G (s ∘ π) (fun y => D (π y)) (fun y => P (π y)) d t →
      RRead T G (s ∘ π) d t v → Series G (N:=s ∘ π) j →
        Adds G (fun _ => 0) (fun y => (R (π y)).cost (d y) (t y) (v y) (j y)) (M:=M ∘ π)
          (fun y => (R (π y)).value (d y) (t y) (v y) (j y))

variable {T}

theorem Executes.pull (h : Executes T B s M D P R) (e : Embeds G B π) :
    Executes T G (s ∘ π) (M ∘ π) (fun y => D (π y)) (fun y => P (π y)) (fun y => R (π y)) :=
  ⟨h.input.pull e,h.paint.pull e,e.nat h.width,fun i => h.visit (e.chain i)⟩

theorem Executes.observe (h : Executes T B s M D P R) (record : Installed T B s D P d t)
    {v : (x : X) → Seen T (d x) (t x)} (g : RRead T B s d t v) :
    Adds B (fun _ => 0) (fun x => viewCost T (R x) (D x) (P x) (d x) (t x) (v x)) (M:=M)
      (fun x => viewValue T (R x) (D x) (P x) (d x) (t x) (v x)) := by
  have jobs : Deposit.All B s (fun _ => 0)
      (fun x j => (R x).cost (d x) (t x) (v x) j) (M:=M)
      (fun x j => (R x).value (d x) (t x) (v x) j) := by
    intro Y E π e j hj
    exact h.visit e (d:=fun y => d (π y)) (t:=fun y => t (π y))
      (v:=fun y => v (π y)) (j:=j) (record.pull e) (g.pull e) hj
  exact (jobs.sum h.input.length).guard (keep_read T h.input h.paint.toFrontMap g)

theorem Executes.views (h : Executes T B s M D P R) (record : Installed T B s D P d t)
    (a : Series B d) (b : Series B t) :
    Adds B (fun _ => 0) (fun x => Fintype.card (Seen T (d x) (t x)) +
        ∑ v, viewCost T (R x) (D x) (P x) (d x) (t x) v) (M:=M)
      (fun x => tagValue T (R x) (D x) (P x) (d x) (t x)) := by
  have : ∀ i, Nonempty (Right T i) := nonemptyR T
  refine Deposit.mixed (Right T) (v:=fun x => Join.zip (d x) (t x)) h.input.length (a.pair b)
    (t:=fun x v => viewCost T (R x) (D x) (P x) (d x) (t x) v)
    (q:=fun x v => viewValue T (R x) (D x) (P x) (d x) (t x) v) ?_
  intro Y E π e v hv
  exact (h.pull e).observe (d:=fun y => d (π y)) (t:=fun y => t (π y)) (v:=v)
    (record.pull e) hv

end BOne.Join
