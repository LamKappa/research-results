import RP.SF167.BadgeJoin
import RP.SF167.ExtraRefund
namespace R67
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {i j : Mask D} {d : D} {t : ℕ}


theorem Badge.extension (g : Net V E D) (P : Finset E) (h : History E) (t : ℕ) :
    g.Extension P h (wanted g P h t) := by
  refine ⟨fun _ => wanted_main _,?_,?_⟩
  · intro i hi j hj
    unfold wanted at hj
    split at hj
    · rcases mem_insert.mp hj with rfl|hj'
      · exact hi
      exact (mem_filter.mp (mem_filter.mp hj').1).1
    exact (mem_singleton.mp hj).symm ▸ hi
  exact fun _ _ hi d hz => Classical.byContradiction fun hh => wanted_sub hi d hh hz

namespace Net
variable {s : E → Mask D} {lead : Finset V → Mask D}

def travel (g : Net V E D) (P F : Finset E) (h : History E) (t : ℕ) (s : E → Mask D)
    (lead : Finset V → Mask D) :=
  let Z := (g.records h P 0).get
  g.worldRebate P F Z univ (g.extraRate P F s Z lead (Badge.wanted g P h t)) (g.fee Z univ)

theorem current {n : ℕ} (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (hf : g.Minimal P F) (hs : g.Routing P F s) (lead : Finset V → Mask D) :
    let w := g.travel P F h n s lead
    (∀ i, 0 ≤ w i ∧ w i ≤ g.publicTime P h i) ∧
    ∀ x : Bid E D,Bid.certified g P (Bid.enlarged (Badge.wanted g P h n) x) →
      ∃ H ⊆ F \ (P ∪ x.buy),g.completes (P ∪ x.buy) H ∧
         g.bill H + ∑ j ∈ x.claim,w j ≤ g.bill F := by
  obtain ⟨j,hj⟩ := hp
  obtain ⟨a,ha,_⟩ := mem_image.mp hj
  have hr := extra_refund lead hf hs (g.ledger_funded hh)
    (g.fee_spec _ _).1 ⟨a,ha⟩ (Badge.extension g P h n) (fun _ _ => hits)
  exact ⟨hr.1,fun x hx => hr.2 _ (fun i : ↥x.masks => i.val) _
    (fun i => hx.1 _ i.property) hx.2⟩

variable [DecidableEq D]

/-- The same prices survive every choice of original-edge purchases and
every subsequent batch of actually executed columns. -/
theorem simultaneously (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (hf : g.Minimal P F) (hs : g.Routing P F s) (lead : Finset V → Mask D) (t : ℕ) :
    let w := g.travel P F h t s lead
    (∀ i, 0 ≤ w i ∧ w i ≤ g.publicTime P h i) ∧
    ∀ {I : Type} [DecidableEq I],∀ x : I → Bid E D,∀ A : Finset I,
      (∀ i ∈ A,Bid.Auth g P (Badge.wanted g P h t) (x i)) →
      let b := Bid.secure x A
      b.buy=A.biUnion (fun i => (x i).buy) ∧ g.bill b.buy ≤ ∑ i ∈ A,g.bill (x i).buy ∧
      ∃ H ⊆ F \ (P ∪ b.buy),g.completes (P ∪ b.buy) H ∧
        g.bill H + ∑ j ∈ b.claim,w j ≤ g.bill F := by
  have ht := current (n:=t) hh hp hf hs lead
  refine ⟨ht.1,?_⟩
  intro I _ x A hx
  obtain ⟨hb,_,h₁,h₂⟩ := Badge.group x A hx
  exact ⟨hb,h₂,ht.2 _ h₁⟩

end Net
end
end R67
