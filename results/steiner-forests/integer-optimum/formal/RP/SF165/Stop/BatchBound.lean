import RP.SF165.Stop.Batch

/-! Cost and units are computed on exactly the same intervals.
All repeated occurrences are charged, including interval collisions. -/

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] {s b : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {v : V} {d : V → ℕ} {c : ℚ}

namespace Auction
variable [QCode V] {A : Auction V W} {Valid : W → Prop}

omit [DecidableEq V] in
theorem Rules.single_price (h : A.Rules Valid c) (hs : s ⊆ A.keys) :
    total A.cost (A.singles s) = mass A.price s := by
  rw [total,singles,List.map_map,serial_sum]
  exact sum_congr rfl fun i hi => (h.single i (hs hi)).2.2

theorem Rules.unused (h : A.Rules Valid c) :
    (∑ j, mass A.price (supplement A.keys A.area A.layout j)) ≤
      Cfg.h*visits*mass A.price A.keys := by
  let l := A.bake.flatMap fun w => List.replicate width w
  have hlo (w) (hw : w ∈ l) : A.area w ⊆ A.keys := by
    obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp hw
    rw [(List.mem_replicate.mp hu').2]
    exact (h.good hu).2.2
  have hl : ∀ i ∈ A.keys, count A.area l i ≤ visits := by
    intro i hi
    rw [show l=A.bake.flatMap (fun w => List.replicate width w) from rfl,scaled,
      h.supply hi,visits]
  have hp := retained (fun v hv => (h.pos v hv).le) hlo hl
  unfold l at hp
  rw [scaled_price,h.total_mass] at hp
  have hs (j) : covered A.area (A.layout j) ⊆ A.keys := by
    intro v hv
    obtain ⟨w,hw,hm⟩ := in_covered.mp hv
    exact (h.from_layout j hw).2 hm
  have hc := restored A.price hs (fun _ hv => h.count_layout hv)
  change _ ≤ ∑ j, mass A.price (covered A.area (A.layout j)) at hp
  rw [visits,Nat.cast_mul] at hc ⊢
  linarith only [hp,hc]

theorem Rules.layout_cost (h : A.Rules Valid c) :
    (∑ j, total A.cost (A.layout j)) ≤
      visits * (c + 13*Cfg.h/2 * mass A.price A.keys) := by
  unfold layout
  rw [assign_prices,scaled_price,visits,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.bill (Nat.cast_nonneg _)

theorem Rules.batch_bill (h : A.Rules Valid c) (hc : 0 ≤ c)
    {P : ℚ} (hp : mass A.price A.keys ≤ P) :
    measure.eval (fun j => total A.cost (A.batch j)) ≤ Cfg.h*c + 10*Cfg.h^2*P := by
  apply charge hc (sum_nonneg fun _ hv => (h.pos _ hv).le) hp
  · exact (h.single_price (Subset.refl _)).le
  have hh (j : Cell) : total A.cost (A.singles (supplement A.keys A.area A.layout j)) =
      mass A.price (supplement A.keys A.area A.layout j) := h.single_price (filter_subset _ _)
  simp only [batch,charge_append,hh,sum_add_distrib]
  exact add_le_add h.layout_cost h.unused

end Auction

end
end R65.Stop.Units
