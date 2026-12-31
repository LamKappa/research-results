import RP.SF165.Ledger.Fixed
/- Based on RP/SF167/AllRefunds.lean, SHA-256 539e49d6db604d4576d74efb79b9b170fd433d370572941ea40d274a017b76bb. -/
namespace R65.Ledger
open Finset R67 R67.Era
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

namespace Fixed
variable {key : Mask D → D} {x : Occ V E → Mask D → ℚ}
    (a : Fixed g P F h T s x)
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hk : Latest g P h key)
include a hc hh hk

theorem all (hp : (g.labels P h).Nonempty)
    (hf : g.Minimal P F) (hr : g.Routing P F s) :
    let w := cash g P F T key x
    (∀ i, 0 ≤ w i ∧ w i ≤ Sale.refundCap*g.publicTime P h i) ∧
    Pricing.removal g P F w := by
  intro w
  let lead := fun (_ : Finset V) => (0 : Mask D)
  have hd := funded hc hh
  obtain ⟨l,r,h₀⟩ := Net.general_data hf hr hd lead
  have h₁ := a.terms hc hh hk h₀
  have he : Nonempty E := by
    obtain ⟨j,hj⟩ := hp
    obtain ⟨d,hd',_⟩ := mem_image.mp hj
    have hz := g.ledger_funded hh
    have hu : ¬g.closed F ((g.records h P 0).get d).cut := fun h =>
      hz.active d hd' (g.serves_iff.mp hf.serves _ (g.closed_union.mpr ⟨hz.old _ hd',h⟩))
    obtain ⟨e,_,_⟩ := g.witness_cross hu
    exact ⟨e⟩
  constructor
  · intro j
    have hn : 0 ≤ flatRate g P F T key j ∧ flatRate g P F T key j ≤ g.publicTime P h j := by
      rw [←read_time hc]
      apply Tier.full_bounds key (allPairs g P F T) j h₀.su h₀.st h₀.dis
        (fun b _ => (recordOf b).pos.le) (fun _ _ => by norm_num) (h₀.hit j)
      intro b hb hh'
      exact disjoint_left.mp h₀.dis hh' (pair_to_mixed hb).1
    have h₂ := sum_nonneg (s:=book g T) fun b hb => a.nn b hb j
    have h₃ := a.scale j
    refine ⟨add_nonneg hn.1 h₂,?_⟩
    change flatRate g P F T key j + (∑ b ∈ book g T,x b j) ≤ _
    linarith only [hn.2,h₃,g.public_nn P h j]
  intro b hb
  exact Net.Receipts.select h₀ h₁ hf hr
    (fun i : ↥b.masks => hb.1 i.val i.property) hb.2
    (fun _ hi => listed hc hi) (peak hc hh hk)

end Fixed
end
end R65.Ledger
