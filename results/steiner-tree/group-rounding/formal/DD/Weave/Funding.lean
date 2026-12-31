import DD.Weave.One
import DD.Weave.Double
import DD.Weave.Relay
/-! The complete high/low book is fixed before any deterministic
selection of a route. Every node prices the same physical solution. -/
namespace DD.Weave
open Price Twig Finset KSum Early Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι)

def table (c : Site V) : Funds :=
  match c.i,c.j with
  | .tip _,.tip _ => uniform (carryFee A c.tree)
  | .tip z,.fork .. => single A c z c.j c.b
  | .fork ..,.tip z => single A c z c.i c.a
  | .fork ..,.fork .. => doubles A c

variable {A} {R : ℝ} {c : Site V}

theorem pay_tips (h : c.OK A) (ch : Late.cherry c.tree) :
    Priced A R c (uniform (carryFee A c.tree)) := by
  have z := h.sort
  have born := Late.full_cherry h.part ch
  have r := mul_le_mul_of_nonneg_right born.2 (c.tree.near_nonneg h.part.legal)
  have le : carryFee A c.tree ≤ A.extra c.tree*c.left/3 := by
    apply r.trans;rw [z];exact le_of_eq (by ring)
  have q := add_nonneg (mul_nonneg (Δ_pos (A.rate c.i)) (show 0 ≤ c.u from le_max_left ..))
    (mul_nonneg (Δ_pos (A.rate c.j)) (show 0 ≤ c.v' from le_max_left ..))
  have gain := available0 h R
  have l := raw0 h
  simp only [Lights,uniform] at l
  change 0 ≤ A.extra c.i * c.u + A.extra c.j * c.v' at q
  simp only [Priced,earned,uniform,levy]
  linarith only [l,q,le,gain]

theorem all_funded (A : World V ι) (R : ℝ) : Backed A R (table A) := by
  intro c h sz
  rw [table]
  split
  · rename_i z y l r
    exact pay_tips h (by rw [Site.tree,l,r];rfl)
  · rename_i z v i a j b l r
    exact single_budget h (.inl ⟨l,rfl,rfl⟩) (by rw [r];trivial) sz
  · rename_i v i a j b z l r
    exact single_budget h (.inr ⟨r,rfl,rfl⟩) (by rw [l];trivial) sz
  · rename_i v i a j b u k p t d l r
    exact double_budget h sz (by rw [l];trivial) (by rw [r];trivial)

end
end DD.Weave
