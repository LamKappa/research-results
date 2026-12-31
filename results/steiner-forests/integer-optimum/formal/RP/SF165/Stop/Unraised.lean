import RP.SF165.Stop.Degrees
import RP.SF165.Stop.Unoccupied

/-! Original-price comparators have no vacant raised cells at any
tick. This includes one-vertex components after a true recut. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {b t u : ℚ}

namespace Scan
variable {a : Scan V I} {n m : ℕ}

variable {f : Preference V}

theorem unraised (h : a.Sound) (h0 : a.q = a.p) (f : Preference V) (n : ℕ) :
    a.vacancy f n = ∅ := by
  have he : a.shown n = a.active n := by rw [shown,active,raised,real,h0]
  apply eq_empty_of_forall_notMem
  intro U hu
  have hn := h.nested.sub (show a.cuts n ⊆ a.edges from live_sub _ _)
  obtain ⟨x,hx,_⟩ := thin_node (ordered hn _) hu
  have hs : x ∈ a.shown n := within (mem_filter.mp hu).1 hx.1
  have ha := true_shown h n
  exact no_real hn ((f.sub ..).trans ha) ha (f.represents _ _ _) hu hx (he ▸ hs)

theorem no_extra (h : a.Sound) (h0 : a.q = a.p) (f : Preference V) :
    a.vacancyTime f = 0 := by
  simp [vacancyTime,Mesh.area,unraised h h0]

theorem leaf_total (h : a.Sound) (h0 : a.q = a.p) (hf : f.ordered a.p a.names)
    (hr : f.best a.names a.root) (j : V) :
    (∑ i ∈ a.edges, a.w i) + a.p a.root - (∑ v ∈ a.support, a.credit f v) ≤
      ∑ v ∈ a.tails j, a.lastLeaf f v := by
  have he := census h hf hr j
  rw [no_extra h h0,add_zero] at he
  exact sub_le_iff_le_add'.mpr he

end Scan

end
end R65.Stop.Cut
