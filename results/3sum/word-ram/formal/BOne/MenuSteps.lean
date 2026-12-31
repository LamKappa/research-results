import BOne.PickRun

/-! The selected rows are accumulated in increasing coordinate
order, though the physical loop counts down. Both the old and new
vectors have exactly the output dimension. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 8192
namespace BOne.MenuCode
open Word3 Word3.Ram Word3.Rank Word3.Rank.FieldRam BOne.Arrays
variable {X Y : Type} {C : Ram.Context X} {E : Ram.Context Y} {π : Y → X}
    {p K : ℕ} [hp : Fact p.Prime] {d n : X → ℕ}
    {r : (x : X) → Fin (n x) → Index p (d x) K}
variable {S T : X → ℕ}
    {v : (x : X) → ℕ → Fin (n x) → Rank.Index p (d x) K}
    {test : (x : X) → Fin (n x) → Rank.Index p (d x) K → Bool}

structure Schedule (C : Ram.Context X) (p K : ℕ) [Fact p.Prime] (d n S T : X → ℕ)
    (v : (x : X) → ℕ → Fin (n x) → Rank.Index p (d x) K)
    (test : (x : X) → Fin (n x) → Rank.Index p (d x) K → Bool) : Prop where
  init : ∀ x, v x 0 = fun _ => (0,0)
  next : ∀ x (i : Fin (n x)), v x (i.val+1) = Function.update (v x i.val) i (pick (test x i))
  compiled : ∀ {Y : Type} {E : Ram.Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : (y : Y) → Fin (n (π y)), NatFast E (fun y => (j y).val) →
      Codes E p K (d ∘ π) (n ∘ π) (fun y => v (π y) (j y).val) →
      Checks E p K (d ∘ π) (S ∘ π) (T ∘ π) (fun y => test (π y) (j y))

def current (n : X → ℕ) (v : (x : X) → ℕ → Fin (n x) → Rank.Index p (d x) K)
    (x : X) (k : ℕ) := table (v x (n x-k))

theorem Schedule.turn (h : Schedule C p K d n S T v test)
    (w : Width C d) (l : Width C n) :
    Iter.Step C n (fun x => n x+pickSpace S x) (fun x _ => T x+n x) (current n v) := by
  intro Y E π e i hi prev
  let pos := fun y => (i y).rev
  have idx : NatFast E (fun y => (pos y).val) := (e.nat l.read).sub (hi.add (.const _ 1))
  have old : Codes E p K (d ∘ π) (n ∘ π) (fun y => v (π y) (pos y).val) := ⟨prev⟩
  have cmd := (h.compiled e pos idx old).read (w.pull e)
  have q : Paid E (fun y => n (π y)+pickSpace S (π y)) (fun y => T (π y)+n (π y))
      (M:=n ∘ π) (fun y => current n v (π y) (i y).val) := by
    refine Arrays.Scalar.bind (L:=n ∘ π) cmd (e.nat l.read) ?_
    intro Z H ρ b pickAt
    have code := (old.pull b).update (fun z => pos (ρ z)) (b.nat idx)
      (v:=fun z => pick (test (π (ρ z)) (pos (ρ z)))) pickAt
    have y := paid (f:=fun z => table (Function.update (v (π (ρ z)) (pos (ρ z)).val)
      (pos (ρ z)) (pick (test (π (ρ z)) (pos (ρ z)))))) ((e.chain b).nat l.read) code.data
    refine y.replace ?_
    intro z j
    have t : n (π (ρ z)) - (i (ρ z)).val = (pos (ρ z)).val + 1 := by
      simp only [pos,Fin.val_rev]
      omega
    dsimp only [current]
    rw [t,h.next]
  exact q.code

end BOne.MenuCode
