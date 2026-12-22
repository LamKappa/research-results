import RP.SF167.VerifiedTrim
import RP.SF167.AnchorExchange
namespace R67.ForestDP
open Finset
variable {V E D R : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) {w : Leaf V E} {es : List E}
    {g : Net V E D} {A : Finset V} {a : Input V E R}

open Net.Anchored
variable [Fintype V] {vs anchors offer : List V} {p : V → ℚ} {x r : V} {z : V → V}

variable {q : V → ℚ} {c : E → ℚ} {d : V → ℚ} {M : Finset E} {bid : List E}


theorem swap_ok (hvs : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (hf : g.Stable es.toFinset p) (hd : g.Prices es.toFinset M p d)
    (hb : g.joins bid.toFinset anchors.toFinset) :
    let H := (reduce g.ends vs es anchors g.cost p).toFinset
    let T := (swap g.ends vs es anchors bid g.cost p).toFinset
    H ⊆ es.toFinset ∧ T ⊆ H ∪ bid.toFinset ∧ g.Stable T p ∧
      g.score T p + ((∑ v ∈ anchors.toFinset, d v)-Net.peak d anchors.toFinset) +
        g.bill (H ∩ bid.toFinset) ≤ g.score es.toFinset p + g.bill bid.toFinset := by
  have hopt := reduce_ok hvs hn hf.forest anchors hf.nn
  have hh := (minimum_exchange g hf hd hopt).2 _ hb
  have ht := settle_ok (g:=g) hvs hn (reduce g.ends vs es anchors g.cost p ++ bid) hf.nn
  dsimp only at ht ⊢
  rw [List.toFinset_append] at ht
  exact ⟨hopt.sub,ht.1,ht.2.1,(add_le_add (add_le_add ht.2.2 le_rfl) le_rfl).trans hh⟩

end R67.ForestDP
