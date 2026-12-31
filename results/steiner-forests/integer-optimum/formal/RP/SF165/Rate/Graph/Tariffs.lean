import RP.SF165.Rate.Graph.Extras
import RP.SF165.Rate.Graph.Single

/-! Marginal estimates for actual one-bit readings. Every row here is
a projected real label, not a putative edge in a public abstraction. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r : E}
  {G : Ends X ↥A} {h i : ↥A} {W : Submodule Bit (Mask D)}
  {x : Mask D} {p : Selection G h}

theorem View.tariff_zero (a : View F s R r A G h) : tariff G R s h 0=0 :=
  readCost_zero a.code.nonzero _

theorem View.tariff_eq (a : View F s R r A G h) (i : ↥A) :
    tariff G R s h (labels R s A i)=useRate G (labels R s A) h i :=
  readCost_apply a.code.unique _ i

theorem View.tariff_root (a : View F s R r A G h) : tariff G R s h (labels R s A h)=1 := by
  rw [a.tariff_eq,useRate,ite_eq_left rfl]

theorem View.tariff_pivot (a : View F s R r A G h) : tariff G R s h (clip R (s r))=1 := by
  rw [←a.anchor,a.tariff_root]

theorem View.tariff_wall (a : View F s R r A G h) (hi : Buddy (labels R s A) h i) :
    tariff G R s h (labels R s A i)=1/2 := by
  rw [a.tariff_eq,wall_price a.code hi]

theorem View.tariff_free (a : View F s R r A G h) (hi : FreeAt (labels R s A) h W x) :
    tariff G R s h x=1/2 := by
  obtain ⟨_,rfl,hb,_⟩ := hi
  exact a.tariff_wall hb

theorem View.tariff_paid (a : View F s R r A G h) (hi : PaidAt (labels R s A) h W x) :
    tariff G R s h x=1/2 := by
  obtain ⟨_,rfl,hb,_⟩ := hi
  exact a.tariff_wall hb

theorem View.tariff_bridge (a : View F s R r A G h) (hi : i ∈ spine (labels R s A) h) :
    tariff G R s h (labels R s A i)=0 := by
  obtain ⟨hn,hv⟩ := (mem_filter.mp hi).2
  have ht := not_or.mp (mt mem_rim.mpr hn)
  rw [a.tariff_eq,useRate,ite_eq_right ht.1,ite_eq_right ht.2,ite_eq_left hv]

theorem View.tariff_spine (a : View F s R r A G h) (hi : BridgeAt (labels R s A) h x) :
    tariff G R s h x=0 := by
  obtain ⟨_,rfl,hb⟩ := hi
  exact a.tariff_bridge hb

theorem View.tariff_outside (a : View F s R r A G h)
    (hi : labels R s A i ∉ whole (labels R s A) h) :
    tariff G R s h (labels R s A i) = if Strong G h i then 1/3 else 1/4 := by
  rw [a.tariff_eq]
  exact visible_price _ (visible_mem.mpr ⟨mem_univ _,hi⟩)

theorem View.tariff_nonbridge (a : View F s R r A G h)
    (hi : OutsideAt (labels R s A) h x) :
    1/4 ≤ tariff G R s h x ∧ tariff G R s h x ≤ 1/3 := by
  obtain ⟨_,rfl,hb⟩ := hi
  rw [a.tariff_outside hb]
  split <;> norm_num

theorem View.tariff_strong (a : View F s R r A G h) (hi : Strong G h i) :
    tariff G R s h (labels R s A i)=1/3 := by
  rw [a.tariff_outside (hi.outside a.code),ite_eq_left hi]

theorem View.tariff_solo (a : View F s R r A G h) (hi : i ∉ rim (labels R s A) h) :
    tariff G R s h (labels R s A i) ≤ 1/3 := by
  have ht := not_or.mp (mt mem_rim.mpr hi)
  rw [a.tariff_eq,useRate,ite_eq_right ht.1,ite_eq_right ht.2]
  split_ifs <;> norm_num

theorem View.tariff_joint (a : View F s R r A G h) (hi : Joint G (labels R s A) h W p i) :
    tariff G R s h (labels R s A i) ≤ 1/3 :=
  (a.tariff_nonbridge ⟨i,rfl,hi.1⟩).2

theorem View.tariff_other (a : View F s R r A G h) (hx : x ≠ labels R s A h) :
    tariff G R s h x ≤ 1/2 := by
  by_cases hv : ∃ i,labels R s A i=x
  · obtain ⟨i,rfl⟩ := hv
    have hn : i ≠ h := fun hu => hx (congrArg (labels R s A) hu)
    rw [a.tariff_eq,useRate,ite_eq_right hn]
    split_ifs <;> norm_num
  rw [tariff,readCost,dite_eq_right hv]
  norm_num

theorem View.tariff_range (a : View F s R r A G h) (x : Mask D) :
    0 ≤ tariff G R s h x ∧ tariff G R s h x ≤ 1 := by
  by_cases hv : ∃ i,labels R s A i=x
  · obtain ⟨i,rfl⟩ := hv
    rw [a.tariff_eq]
    exact rate_range ..
  rw [tariff,readCost,dite_eq_right hv]
  exact ⟨le_rfl,zero_le_one⟩

end
end R65.Rate.Graph
