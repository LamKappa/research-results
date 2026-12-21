import Word3.LinkPageRun

/-! The cell of a current or candidate labeling is exactly Rank.Data's
weighted cell. Both equivalences use the very same high and low plan. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task
variable (x : Task p m W) (b : Orbit.Fixed p (25*m)) (next : Bool)

theorem full_eq (u v : Rank.Dig p x.J.dim) :
    (x.installed b next).full u = (x.installed b next).full v ↔
      Axes.base p m x.a x.J.D u = Axes.base p m x.a x.J.D v ∧
        x.result b next u = x.result b next v := by
  have h := same_pass b (candidate b x.a) x.J.D (split p m x.a) rankOrder x.v u v
  cases next
  · exact h
  · have hh := Rank.Plan.lowStep_refines (x.Z b).1 x.row u v
    exact hh.trans ((and_congr h Iff.rfl).trans
      (and_assoc.trans (and_congr Iff.rfl (Rank.Plan.prepend_eq _ x.row _ _).symm)))

theorem cell_iff (a u c : ℤ) (e : Rank.Dig p x.h) :
    let L := (x.table b next).L
    let P := x.installed b next
    (L.x a).1 = highMap p m x.a e ∧ L.x a + L.y u = L.z c ↔
      P.high (x.J.D.x a) = e ∧
      P.full (x.J.D.x a) + P.full (x.J.D.y u) = P.full (x.J.D.z c) := by
  intro L P
  have left : (L.x a).1 = highMap p m x.a e ↔ P.high (x.J.D.x a) = e := by
    unfold P
    rw [current_high]
    exact (highMap p m x.a).injective.eq_iff
  refine and_congr left ?_
  rw [←map_add]
  exact (label_test (Axes.base p m x.a x.J.D) (x.result b next) (x.J.D.x a)
    (x.J.D.y u) (x.J.D.z c)).trans (x.full_eq b next _ _).symm

theorem weighted (c : ℤ) (e : Rank.Dig p x.h) (fa fb : ℤ → ℤ) :
    let L := (x.table b next).L
    Probe.Cell L fa fb c (highMap p m x.a e).1 (highMap p m x.a e).2 =
      x.J.D.weighted (x.installed b next) c e fa fb := by
  intro L
  let P := x.installed b next
  have eq : x.J.D.selectedCell P c e =
      (L.left ×ˢ L.right).filter fun r =>
        (L.x r.1).1=highMap p m x.a e ∧ L.x r.1 + L.y r.2 = L.z c := by
    ext r
    rw [Rank.Data.selectedCell,Rank.fiber,mem_filter,Rank.Data.records,Rank.mem_kept,
      Rank.residual,map_sub,map_add,sub_eq_zero,mem_filter,mem_product]
    change (((r.1 ∈ L.left ∧ r.2 ∈ L.right) ∧
      P.full (x.J.D.x r.1) + P.full (x.J.D.y r.2) = P.full (x.J.D.z c)) ∧
      P.high (x.J.D.x r.1)=e) ↔ (r.1∈L.left ∧ r.2∈L.right) ∧ _
    have link := x.cell_iff b next r.1 r.2 c e
    exact ⟨fun h => ⟨h.1.1,link.mpr ⟨h.2,h.1.2⟩⟩,
      fun h => ⟨⟨h.1,(link.mp h.2).2⟩,(link.mp h.2).1⟩⟩
  rw [Rank.Data.weighted,eq,sum_filter,sum_product]
  unfold Probe.Cell
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro u _
  exact if_congr Iff.rfl rfl rfl

end Task
end Word3.Probe.Link.Launch
