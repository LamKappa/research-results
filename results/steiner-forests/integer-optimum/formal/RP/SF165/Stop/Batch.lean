import RP.SF165.Stop.Placement
import RP.SF165.Stop.Bake
import RP.SF165.Stop.Measure

/-! A public deterministic family of genuine batches. It can be
traversed exhaustively, without generating any auxiliary random variables. -/

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] {s b : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {v : V} {d : V → ℕ} {c : ℚ}

namespace Auction
variable [QCode V] {A : Auction V W} {Valid : W → Prop}

def layout (A : Auction V W) :=
  assign A.area A.price (A.bake.flatMap (fun w => List.replicate width w))

def singles (A : Auction V W) (s : Finset V) :=
  s.serial.map A.solo

def batch (A : Auction V W) : Draw → List W
  | none => A.singles A.keys
  | some j => A.layout j ++ A.singles (supplement A.keys A.area A.layout j)

def touched (A : Auction V W) (j : Draw) := covered A.area (A.batch j)

theorem Rules.from_layout (h : A.Rules Valid c) (j : Cell) (hw : w ∈ A.layout j) :
    Valid w ∧ A.area w ⊆ A.keys := by
  obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp
    (assign_ids A.area A.price (A.bake.flatMap (fun w => List.replicate width w)) j _ hw)
  obtain rfl := (List.mem_replicate.mp hu').2
  exact ⟨(h.good hu).1,(h.good hu).2.2⟩

omit [DecidableEq V] in
theorem Rules.from_single (h : A.Rules Valid c) (hs : s ⊆ A.keys)
    (hw : w ∈ A.singles s) : Valid w ∧ A.area w ⊆ A.keys := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  have hi' := hs (mem_serial.mp hi)
  obtain ⟨hu,ha,_⟩ := h.single i hi'
  exact ⟨hu,ha.symm ▸ singleton_subset_iff.mpr hi'⟩

theorem Rules.from_batch (h : A.Rules Valid c) (j : Draw) (hw : w ∈ A.batch j) :
    Valid w ∧ A.area w ⊆ A.keys := by
  rcases j with _|j
  · exact h.from_single (Subset.refl _) hw
  exact (List.mem_append.mp hw).elim (h.from_layout j)
    (h.from_single (filter_subset _ _))

theorem Rules.cover_single (h : A.Rules Valid c) (hs : s ⊆ A.keys) :
    covered A.area (A.singles s) = s := by
  ext i
  rw [in_covered]
  constructor
  · rintro ⟨w,hw,hi⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    have hx := mem_serial.mp hv
    rw [(h.single _ (hs hx)).2.1,mem_singleton] at hi
    exact hi.symm ▸ hx
  exact fun hi => ⟨A.solo i,List.mem_map.mpr ⟨i,mem_serial.mpr hi,rfl⟩,
    by rw [(h.single _ (hs hi)).2.1];exact mem_singleton_self _⟩

theorem Rules.cover_all (h : A.Rules Valid c) : A.touched none = A.keys :=
  h.cover_single (Subset.refl _)

theorem Rules.cover_one (h : A.Rules Valid c) (j : Cell) :
    A.touched (some j) = expanded A.keys A.area A.layout j := by
  rw [touched,batch,expanded]
  refine Eq.trans (b:=covered A.area (A.layout j) ∪ covered A.area (A.singles (supplement A.keys A.area A.layout j))) ?_ ?_
  rotate_left
  · rw [h.cover_single (s:=supplement A.keys A.area A.layout j) (filter_subset _ _)]
  ext v
  simp only [in_covered,List.mem_append,mem_union]
  constructor
  · rintro ⟨w,hw,hv⟩
    exact hw.elim (fun h' => Or.inl ⟨w,h',hv⟩) (fun h' => Or.inr ⟨w,h',hv⟩)
  rintro (⟨w,hw,hv⟩|⟨w,hw,hv⟩)
  · exact ⟨w,Or.inl hw,hv⟩
  exact ⟨w,Or.inr hw,hv⟩

theorem Rules.count_layout (h : A.Rules Valid c) (hv : v ∈ A.keys) :
    (occupied A.area A.layout v).card ≤ visits := by
  refine le_trans (at_most A.area A.price (A.bake.flatMap
    (fun w => List.replicate width w)) v) ?_
  rw [scaled,h.supply hv,visits]

theorem Rules.marginal (h : A.Rules Valid c) (hv : v ∈ A.keys) :
    measure.eval (fun j => mark (v ∈ A.touched j)) = Cfg.h := by
  apply marked
  · rw [h.cover_all]; exact hv
  simp only [h.cover_one]
  exact completed hv (h.count_layout hv)

theorem Rules.joint (h : A.Rules Valid c) (hv : v ∈ A.keys) {u : V} (hu : u ∈ A.keys) :
    (1-Cfg.h)^2 ≤ measure.eval (fun j => mark (v ∉ A.touched j ∧ u ∉ A.touched j)) := by
  apply avoid_both _ _ _ _ (h.marginal hv) (h.marginal hu)
  · rw [h.cover_all]; exact hv
  rw [h.cover_all]; exact hu

end Auction

end
end R65.Stop.Units
