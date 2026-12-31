import RP.SF165.Stop.Champions
import RP.SF165.Stop.Connection
import RP.SF165.Stop.Ordinary

/-! The earliest comparison is an attainable whole-graph increment
on every actual old trial equivalence. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

variable {f : Cut.Preference V}

theorem all_rent (g : Net V E D) (F : Finset E) (hp : ∀ v, 0 ≤ p v) :
    NetCost.rent g F (live univ p) p = g.rent F p := by
  have he : Band.masked p (live univ p) = p := by
    funext v
    unfold Band.masked
    split
    · rfl
    next hn => exact (dead_zero (fun x _ => hp x) (mem_univ _) hn).symm
  rw [NetCost.rent,he]

variable (h : Field g N F K p rank a t o w m)
include h

theorem early_channels (hf : f.ordered p univ) (hs : S ⊆ live univ p) :
    NetCost.Request (Body.changed g w) (F ∪ K) (live univ p) S ∅ p
      (credit g F K p a w m f) := by
  refine ⟨h.forest,hs,?_⟩
  intro x hx y hy hne hpos hle hw
  obtain ⟨i,_,hi,he⟩ := Mesh.last_at hpos
  have he' : credit g F K p a w m f x = m.time (i+1) := he
  have hy' := saved hf ((m.rising (Nat.lt_succ_self i)).trans_le (he'.ge.trans hle))
  have hd : ¬g.walk (pool g F K p a w m i) x y :=
    fun h' => hne (independent _ _ _ _ _ hi _ hy' h')
  rw [he']
  apply path_refund h hw (best_sub _ _ _ _ hi) (best_sub _ _ _ _ hy') hd
  intro v hv
  obtain ⟨_,hh⟩ := mem_filter.mp ((mem_union.mp hv).resolve_left (notMem_empty _))
  exact he'.ge.trans (hh.trans (available h _ _))

theorem early_cost (hf : f.ordered p univ) (hs : S ⊆ live univ p) :
    NetCost.Allows g N p S (live univ p)
      (t + o.G - ∑ v ∈ S, credit g F K p a w m f v) := by
  intro H X hx
  obtain ⟨R,hr⟩ := (early_channels h hf hs).inserted H hx
  refine ⟨R,hr.sub.trans h.materials,?_⟩
  have hp : NetCost.Funds (live univ p) S p (credit g F K p a w m f) p :=
    ⟨h.nn,fun _ _ => le_rfl,fun _ _ => available h _ _⟩
  have he := hr.rule p hp
  change (Body.changed g w).bill R + NetCost.rent g (H ∪ R) (X ∪ live univ p) p +
      (∑ v ∈ S, credit g F K p a w m f v) ≤
      (Body.changed g w).bill (F ∪ K) + NetCost.rent g (F ∪ K) (live univ p) p +
      NetCost.rent g H X p at he
  have hb := Body.restore hr.sub (fun _ hi => h.lower_price hi)
  rw [all_rent _ _ h.nn] at he
  linarith only [he,hb,g.disjoint_bill h.separate,h.book,h.quota]

end Layer

end
end R65.Stop
