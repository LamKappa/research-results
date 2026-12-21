import Word3.ColumnInvoke
import Word3.Fill

/-! Reuse a local procedure inside a larger arena, retaining both the
caller's live prefix and the region after the explicitly priced span. -/
set_option autoImplicit false
namespace Word3.Ram
variable {I m y : Store} {r s h t w : ℕ} {c : Code}

theorem Run.more (a : Run I r s w c m y t) (bound : s ≤ h) : Run I r h w c m y t := by
  induction a with
  | skip => exact .skip
  | @atom x i addr size =>
    have b : i.access h r x := by cases i <;> simp only [Instr.access] at * <;> omega
    exact .atom b size
  | seq _ _ ia ib => exact .seq ia ib
  | test i _ ih => exact .test (i.trans_le bound) ih
  | stop i e => exact .stop (i.trans_le bound) e
  | next i e _ _ ia ib => exact .next (i.trans_le bound) e ia ib

variable {X : Type} {C : Context X} {L B N : X → ℕ} {f : X → Store → Store → Prop}

def Stays (C : Context X) (B N : X → ℕ) (f : X → Store → Store → Prop) : Goal X :=
  fun x _ m y => f x (Relocate.view (B x) m) (Relocate.view (B x) y) ∧
    Fill.Frame C B N x m y

theorem framed_call {word clock : ℕ}
    (hb : NatFast C B)
    (room : ∀ {x D m}, C.ready x D m → C.fence x ≤ B x ∧ B x+N x ≤ D.words)
    (run : ∀ {x D m}, C.ready x D m → (C.n x+2)^word ≤ D.limit →
      D.words ≤ D.limit → Fits D.limit m →
      ∃ y t, Run D.input D.length (N x) D.limit c (Relocate.view (B x) m) y t ∧
        t ≤ charge (C.n x) (L x) clock ∧ f x (Relocate.view (B x) m) y) :
    Does C L (Stays C B N f) := by
  let p := fun x a b => f x a b ∧ ∀ i ≥ N x, b i=a i
  have good {x D m} (r : C.ready x D m) : C.fence x ≤ B x ∧ B x ≤ D.words :=
    ⟨(room r).1,(Nat.le_add_right ..).trans (room r).2⟩
  have localRun : Does C L (Columns.Returned C B p) := by
    apply Columns.invoke (body:=c) (clock:=clock) (width:=word) hb good
    intro x D m r hw hs hm
    obtain ⟨out,t,act,ticks,done⟩ := run r hw hs hm
    have high := (room r).2
    exact ⟨out,t,act.more (by omega),ticks,done,fun _ h => act.outside h⟩
  apply localRun.imp
  rintro x D m out _ ⟨⟨done,h⟩,u⟩
  refine ⟨done,?_⟩
  rintro i hi (l|l)
  · exact u i l hi
  · have e := h (i-B x) (by omega)
    simpa [Relocate.view,Nat.add_sub_of_le (by omega : B x ≤ i)] using e

end Word3.Ram
