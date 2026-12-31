import RP.SF165.Rate.Graph.Named
import RP.SF165.Rate.Graph.Border

/-! A particular representative system, shared by every comparison below.
The graph vertices are auxiliary. Each representative is a real edge ID. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical

variable {V X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r : E}
  {G : Ends X ↥A} {h : ↥A}

structure View (F : Finset E) (s : E → Mask D) (R : Finset D) (r : E)
    (A : Finset E) (G : Ends X ↥A) (h : ↥A) : Prop where
  sub : A ⊆ pool R F s
  represented : ∀ i ∈ pool R F s,∃ j : ↥A,labels R s A j = clip R (s i)
  code : Code G (labels R s A)
  anchor : labels R s A h = clip R (s r)

theorem view [DecidableEq E] [Fintype V] {P : Finset E} {g : Net V E D}
    (hm : g.Minimal P F) (hr : g.Routing P F s) (ht : r ∈ pool R F s) :
    ∃ (A : Finset E) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (G : Ends X ↥A) (h : ↥A),View F s R r A G h := by
  obtain ⟨A,hA,he,Y,fy,dy,H,c⟩ := physical_code hm hr R
  obtain ⟨h,h₁⟩ := represented he ht
  exact ⟨A,Y,fy,dy,H,h,hA,fun _ hi => represented he hi,c,h₁⟩

def readCost (v : E → Mask D) (x : E → ℚ) (z : Mask D) :=
  if h : ∃ i,v i=z then x h.choose else 0

omit [DecidableEq D] in
theorem readCost_apply {v : E → Mask D} (hi : Function.Injective v) (x : E → ℚ) (e : E) :
    readCost v x (v e) = x e := by
  have he : ∃ i,v i=v e := ⟨e,rfl⟩
  rw [readCost,dite_eq_left he,hi he.choose_spec]

omit [DecidableEq D] in
theorem readCost_zero {v : E → Mask D} (hi : ∀ i,v i ≠ 0) (x : E → ℚ) :
    readCost v x 0 = 0 := by
  rw [readCost,dite_eq_right (show ¬∃ i,v i=0 from fun ⟨i,h⟩ => hi i h)]

theorem View.same (a : View F s R r A G h) (j : ↥A) : j.val ∈ F :=
  (in_pool.mp (a.sub j.property)).1

end
end R65.Rate.Graph
