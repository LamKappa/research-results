import BOne.MenuIndex
import BOne.Menu
import Word3.SeriesJoin

/-! A supplied menu number determines the whole row. The fixed
coefficient program may be rerun for each unfixed coordinate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace BOne.MenuCode
open Word3 Word3.Ram Word3.Rank Word3.Rank.FieldRam Word3.Rank.DotRam
variable {X : Type} {C : Ram.Context X} {p K n : ℕ} [hp : Fact p.Prime]
    {d : X → ℕ} {m : (x : X) → Index p (d x) K}

theorem component (w : Width C d) (h : NatFast C (fun x => serial (m x))) :
    Series C (N:=d) (fun x => wordVector p (d x) K (m x)) := by
  constructor
  intro Y E π e i hi
  have wd := w.pull e
  have h₁ := ((e.nat h).mul wd.read).add hi
  have h₂ := entry (p:=p) (K:=K) wd h₁
    (fun y => Kron.block_lt (below (m (π y))) (i y).isLt)
  apply Static.decode ZMod.val (ZMod.val_injective p)
  exact h₂.change fun y => by
    rw [row_entry p (d (π y)) K (serial (m (π y))) (i y),decode]

theorem value_eq (j : Index p n K) (x : Dig p n) :
    ∑ i, x i * wordVector p n K j i = menu p n K j x := by
  rw [←Rows.evaluated_eq]
  exact (Rows.dot_value x _).symm

theorem evaluate (w : Width C d) (h : NatFast C (fun x => serial (m x)))
    {v : (x : X) → Dig p (d x)} (g : Series C v) :
    Static C (fun x => menu p (d x) K (m x) (v x)) :=
  ((g.zip (component w h) (·*·)).sum w).change fun _ => value_eq _ _

theorem extra {v : (x : X) → Dig p (d x)} (h : Series C v) :
    Series C (N:=fun x => d x+1) (fun x => Menu.homogenize (v x)) := by
  constructor
  intro Y E π e j hj k
  let P := fun y => (j y).val = 0
  refine NatFast.cases (P:=P) (hj.eq (.const _ 0)) ?_ ?_
  · apply (NatFast.const _ (k 1)).change
    intro y
    have hz : j y.1 = 0 := Fin.ext y.2
    simp [hz,Menu.homog_at]
  · have u := E.enter (fun y => ¬P y)
    let i := fun y : {y // ¬P y} => (⟨(j y.1).val-1,by
      have h₁ := (j y.1).isLt
      have h₂ : (j y.1).val ≠ 0 := y.2
      omega⟩ : Fin (d (π y.1)))
    have b : NatFast _ (fun y => (i y).val) := (u.nat hj).sub (.const _ 1)
    apply (h.get (e.chain u) i b k).change
    intro y
    have he : j y.1 = (i y).succ := by
      have h : (j y.1).val ≠ 0 := y.2
      apply Fin.ext
      change (j y.1).val = (j y.1).val-1+1
      omega
    simp [he,Menu.homogenize]

end BOne.MenuCode
