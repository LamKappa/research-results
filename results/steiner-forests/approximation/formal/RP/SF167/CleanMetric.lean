import RP.SF167.CleanValue
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band


variable [Fintype J]

def extendedPrice (a : I → Pouch D) (dev : Device V I J) (b : ℚ)
    (hq : Ruler g q) (x y : V) :=
  min (groundPrice g x y) (lowestCost a dev b hq x y+4*b)

theorem ordinary_leg (a : I → Pouch D) (dev : Device V I J) (b : ℚ) (hq : Ruler g q)
    (hx : g.walk univ x y) : lowestCost a dev b hq x y ≤ q x y :=
  (cost_low a dev b hq hx).2 _ _ (.direct hx)

theorem lowest_swap (a : I → Pouch D) (dev : Device V I J) (b : ℚ)
    (hq : Ruler g q) (hw : g.walk univ x y) :
    lowestCost a dev b hq x y=lowestCost a dev b hq y x := by
  obtain ⟨_,h₁⟩ := (cost_low a dev b hq hw).1
  obtain ⟨_,h₂⟩ := (cost_low a dev b hq (g.walk_symm hw)).1
  exact le_antisymm ((h₂.flip hq).floor hq) ((h₁.flip hq).floor hq)

theorem extend_triangle (a : I → Pouch D) (dev : Device V I J) (hb : 0 ≤ b)
    (hq : Ruler g q) (hx : g.walk univ x y) (hy : g.walk univ y z) :
    extendedPrice a dev b hq x z ≤ extendedPrice a dev b hq x y + extendedPrice a dev b hq y z := by
  obtain ⟨_,h₁⟩ := (cost_low a dev b hq hx).1
  obtain ⟨_,h₂⟩ := (cost_low a dev b hq hy).1
  have h3 := (ChainBid.glue (.direct hx) h₂ hq (disjoint_empty_left _)).floor hq
  have h4 := (h₁.glue (.direct hy) hq (disjoint_empty_right _)).floor hq
  obtain ⟨_,h5⟩ := h₁.merge h₂ hq hb
  have h6 := h5.floor hq
  simp only [extendedPrice,groundPrice,hx,hy,g.walk_trans hx hy,ite_true]
  by_cases left : direct g x y ≤ lowestCost a dev b hq x y + 4*b
  · rw [min_eq_left left]
    by_cases right : direct g y z ≤ lowestCost a dev b hq y z + 4*b
    · rw [min_eq_left right]
      exact (min_le_left ..).trans (direct_tri hx hy)
    rw [min_eq_right (le_of_not_ge right)]
    exact (min_le_right ..).trans (by linarith only [h3,hq.le hx])
  rw [min_eq_right (le_of_not_ge left)]
  by_cases right : direct g y z ≤ lowestCost a dev b hq y z + 4*b
  · rw [min_eq_left right]
    exact (min_le_right ..).trans (by linarith only [h4,hq.le hy])
  rw [min_eq_right (le_of_not_ge right)]
  exact (min_le_right ..).trans (by linarith only [h6,hb])

theorem extended_ok (a : I → Pouch D) (dev : Device V I J) (hb : 0 ≤ b)
    (hq : Ruler g q) : Ruler g (extendedPrice a dev b hq) := by
  have h0 (u v : V) : 0 ≤ lowestCost a dev b hq u v := by
    by_cases hw : g.walk univ u v
    · obtain ⟨_,h⟩ := (cost_low a dev b hq hw).1
      exact h.nonnegative hq
    rw [lowestCost,dite_eq_right hw]
  have h1 (u v) : 0 ≤ extendedPrice a dev b hq u v :=
    le_min ((ruler_start g).nn _ _) (add_nonneg (h0 u v) (by positivity))
  refine ⟨h1,fun x => le_antisymm ((min_le_left ..).trans_eq ((ruler_start g).free x))
    (h1 x x),?_,fun h h' => extend_triangle a dev hb hq h h',?_⟩
  · intro x y hw
    rw [extendedPrice,extendedPrice,(ruler_start g).swap hw,lowest_swap _ _ _ hq hw]
  intro x y hw
  exact (min_le_left ..).trans ((ruler_start g).le hw)

end
end R67.Parcel
