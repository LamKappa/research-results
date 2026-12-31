import RP.SF165.Rate.Graph.Quoted

/-! Extra claims for secondary double crossings are ordinary quotient
proxies. They carry no port-eligible claim in the joint extension. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r e f : E}
  {G : Ends X ↥A} {h i j k : ↥A} {W : Submodule Bit (Mask D)}
  {p : Selection G h} {x y z : Mask D} {Ask : Mask D → Prop}


theorem cover_left {u v : ℚ} (hu : 1/2 ≤ u) (hv : 0 ≤ v) : 1/2 ≤ u+v :=
  hu.trans (le_add_of_nonneg_right hv)
theorem cover_right {u v : ℚ} (hu : 0 ≤ u) (hv : 1/2 ≤ v) : 1/2 ≤ u+v :=
  hv.trans (le_add_of_nonneg_left hu)

theorem View.proxy_quote (a : View F s R r A G h) (p : Selection G h)
    (ha : Actual (labels R s A) x) (hb : Actual (labels R s A) y)
    (hn : x+y ∉ W) (hx : x ≠ labels R s A h) (hy : y ≠ labels R s A h) :
    let c := listing G R s h W p
    1/2 ≤ c.dark x+c.dark y ∨ 4/3 ≤ c.light x+c.light y ∨
      (7/6 ≤ c.light x+c.light y ∧ Cfg.portion/4 ≤ c.row (x+y)) := by
  have hx' := a.tariff_other hx
  have hy' := a.tariff_other hy
  have nx := (down_range (labels R s A) h W x).1
  have ny := (down_range (labels R s A) h W y).1
  rcases Graph.secondary ha hb hn rfl h with he|he|he|he|he|he|he|he|he|he|he
  · contradiction
  · contradiction
  · subst x
    exact .inl (cover_left ((show (1:ℚ)/2≤1 by norm_num).trans_eq (down_zero ..).symm) ny)
  · subst y
    exact .inl (cover_right nx ((show (1:ℚ)/2≤1 by norm_num).trans_eq (down_zero ..).symm))
  · right;left
    simp only [listing,a.tariff_spine he]
    linarith only [hy']
  · right;left
    simp only [listing,a.tariff_spine he]
    linarith only [hx']
  · exact .inl (cover_left he.down_le ny)
  · exact .inl (cover_right nx he.down_le)
  · right;left
    simp only [listing]
    linarith only [(a.tariff_nonbridge he.1).2,(a.tariff_nonbridge he.2).2]
  · right;right
    refine ⟨?_,he.2.2.quote G p⟩
    simp only [listing]
    linarith only [hx',(a.tariff_nonbridge he.2.1).2]
  right;right
  refine ⟨?_,he.2.2.quote G p⟩
  simp only [listing]
  linarith only [hy',(a.tariff_nonbridge he.1).2]

end
end R65.Rate.Graph
