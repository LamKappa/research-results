import BOne.MenuRow
import BOne.Paid

/-! Each row is stored by the index of its two extension elements.
The coefficient computation includes search for the same modulus
as in the definition of the row menu. -/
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

def table {n d K : ℕ} (r : Fin n → Index p d K) (j : Fin n) := (serial (r j):ℤ)

structure Codes (C : Ram.Context X) (p K : ℕ) [Fact p.Prime] (d n : X → ℕ)
    (r : (x : X) → Fin (n x) → Index p (d x) K) : Prop where
  data : Fill.Local C n (fun x => table (r x))

theorem Codes.pull (h : Codes C p K d n r) (e : Embeds E C π) :
    Codes E p K (d ∘ π) (n ∘ π) (fun y => r (π y)) :=
  ⟨fun z => h.data (e.chain z)⟩

theorem Codes.get (h : Codes C p K d n r) (i : (x : X) → Fin (n x))
    (a : NatFast C (fun x => (i x).val)) :
    NatFast C (fun x => serial (r x (i x))) :=
  h.data C.self i a

theorem Codes.update (h : Codes C p K d n r) (i : (x : X) → Fin (n x))
    (a : NatFast C (fun x => (i x).val)) {v : (x : X) → Index p (d x) K}
    (z : NatFast C (fun x => serial (v x))) :
    Codes C p K d n (fun x => Function.update (r x) (i x) (v x)) := by
  constructor
  intro Y E π e j hj
  have b : Tests E (fun y => (j y).val = (i (π y)).val) := hj.eq (e.nat a)
  have l := Ram.Fast.ite b (e.value z) (h.data e j hj)
  apply l.change
  intro y
  by_cases u : j y = i (π y)
  · simp [u,table]
  · simp [table,u,show (j y).val ≠ (i (π y)).val from fun a => u (Fin.ext a)]

theorem Codes.vector (h : Codes C p K d n r) (w : Width C d)
    {v : (x : X) → Dig p (d x)} (z : Series C v) :
    Series C (N:=n) (fun x i => menu p (d x) K (r x i) (v x)) := by
  constructor
  intro Y E π e i hi
  exact evaluate (m:=fun y => r (π y) (i y)) (w.pull e)
    ((h.pull e).get i hi) (z.pull e)

end BOne.MenuCode
