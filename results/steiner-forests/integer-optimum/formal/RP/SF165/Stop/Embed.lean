import RP.SF165.Stop.Transfer
import RP.SF165.Stop.FinishService

/-! The old declaration graph is an extra free layer on the trial
graph. Real and virtual comparison edges are embedded through the
same injection. Their prices and every tested component are preserved. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

namespace Transfer
variable {d : Domain V E D}

omit [DecidableEq V] [Fintype V] in
theorem map_add (V : Type) [DecidableEq V] (F K : Finset E) :
    realIds V F ∪ realIds V K = realIds V (F ∪ K) := (map_union ..).symm

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem cost_map (d : Domain V E D) (F : Finset E) :
    d.net.bill (realIds V F) = d.g.bill F := by rw [bill,realIds,sum_map];rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem light_map (d : Domain V E D) (K : Finset E) (b : ℚ) :
    light d.net (realIds V K) b = realIds V (light d.g K b) := by
  ext v
  cases v with
  | inl i => rw [light,mem_filter,real_mem,real_mem,light,mem_filter];rfl
  | inr i => simp [light]

omit [Fintype V] in
theorem reaches_map (h : reaches d.net (realIds V F) (realIds V K) U W b) :
    reaches d.g F K U W b := by
  obtain ⟨x,hx,y,hy,hw⟩ := h
  rw [light_map,map_add] at hw
  exact ⟨x,hx,y,hy,d.g.real_walk.mp hw⟩

theorem lift_board (h : Board d.g d.ids F K d.p d.rank a t o) :
    Board d.net d.stock (realIds V F) (realIds V K) d.p d.rank a t o := by
  have he : d.net.parts (realIds V F) = d.g.parts F := real_parts d.g F
  refine ⟨h.nn,?_,?_,?_,(cost_map d F).trans h.book,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [map_add]
    exact real_subset V h.materials
  · rw [map_add]
    exact real_forest h.forest
  · apply disjoint_left.mpr
    intro e h₁ h₂
    cases e with
    | inl e => exact disjoint_left.mp h.separate (real_mem.mp h₁) (real_mem.mp h₂)
    | inr e => exact fake_not_real h₁
  · rw [cost_map,map_add,rent,show d.net.parts (realIds V (F ∪ K)) = _ from real_parts d.g (F ∪ K)]
    exact h.quota
  · intro i hi
    cases i with
    | inl i => exact h.sides _ (real_mem.mp hi)
    | inr i => exact (fake_not_real hi).elim
  · rw [he];exact h.owners
  · rw [he];exact h.first
  · rw [he];exact h.second
  · rw [he];exact h.missing
  · rw [he];exact h.two
  · rw [he];exact h.allowance
  · rw [he]
    exact fun _ hu _ hw hn h' => h.unique _ hu _ hw hn (reaches_map h')
  rw [he]
  exact fun _ hu _ hw hn hs hm h' => h.solo _ hu _ hw hn hs hm (reaches_map h')

end Transfer

end
end R65.Stop
