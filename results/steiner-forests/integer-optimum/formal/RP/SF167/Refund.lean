import RP.SF167.PhysicalPrice

/-! A mixed single/quarter/one-side invoice and its genuinely realizable
residual. This interface takes explicit surviving records. The construction
of those records from a growth history is a separate obligation. -/
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
open Contacts
variable {V E D T R ι : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
  [Fintype D] [Fintype ι] [DecidableEq T] (g : Net V E D)
variable {P F Q : Finset E} {s : E → Mask D}

def classPrice (F G : Finset E) (s : E → Mask D) (i : E) :=
   g.bill (classIDs F s (rows s G) (s i))

/-- The graph, public action and physical comparator are shared by all three
sources of the refund. Here G consists of the already refundable true edges.
A contains one edge per remaining nonzero class modulo those rows. -/
structure Traces (P F G A : Finset E) (s : E → Mask D) (DuesSet : Finset R)
    (lo hi : R → E) (marked : Finset E) (τ : E → ℚ) : Prop where
  gsub : G ⊆ F
  asub : A ⊆ F
  sep : Disjoint A G
  live : ∀ i ∈ A, shortRow s G i ≠ 0
  simple : Set.InjOn (shortRow s G) A
  unique : Set.InjOn (g.owner P F) marked
  ends : ∀ j ∈ DuesSet, lo j ∈ A ∧ hi j ∈ A
  distinct : ∀ j ∈ DuesSet, g.owner P F (lo j) ≠ g.owner P F (hi j)
  marker : ∀ j ∈ DuesSet, lo j ∈ marked ∨ hi j ∈ marked
  timing : ∀ j ∈ DuesSet, ∀ i k, (i=lo j ∧ k=hi j ∨ i=hi j ∧ k=lo j) →
    i ∈ marked → k ∉ marked → ∀ l ∈ marked,
        g.owner P F k = g.owner P F l → τ i < τ l

theorem mixed_refund (h : g.Minimal P F) (hr : g.Routing P F s)
    {masks : ι → Mask D} (hp : ∀ j, g.realizes P Q (masks j))
    {G A : Finset E} {DuesSet : Finset R} {lo hi : R → E}
    {marked : Finset E} {τ : E → ℚ} {y m : R → ℚ}
    (trace : g.Traces P F G A s DuesSet lo hi marked τ)
    (dues : Dues DuesSet lo hi marked (g.classPrice F G s) y m)
    (S : Finset T) (l r : T → Mask D) (q : T → ℚ)
    (left : ∀ i ∈ S, q i ≤ g.bill (F.filter fun e => s e = l i))
    (right : ∀ i ∈ S, q i ≤ g.bill (F.filter fun e => s e = r i))
    (privateKey : ∀ i ∈ S, ∃ d, (l i+r i) d ≠ 0 ∧
      (∀ j ∈ S, j ≠ i → (l j+r j) d = 0) ∧
      ∀ x ∈ rows (pairSum s lo hi) DuesSet ⊔ rows s G, x d = 0)
    (auth : faithful (evalRows masks) (rows (fun i => l i+r i) S ⊔
      (rows (pairSum s lo hi) DuesSet ⊔ rows s G))) :
    ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
      g.bill H + g.bill (zone F s (rows s G)) +
        (∑ j ∈ DuesSet, m j*y j)/4 + (∑ i ∈ S, q i) ≤ g.bill F := by
  have hf : Contacts (shortRow s G) (g.owner P F) A DuesSet lo hi marked τ :=
    ⟨g.factors h hr trace.asub trace.gsub trace.sep trace.live trace.simple,
      trace.unique,trace.ends,trace.distinct,trace.marker,trace.timing⟩
  have bind := private_keys (rows (pairSum s lo hi) DuesSet ⊔ rows s G)
    (fun i => l i+r i) S privateKey
  obtain ⟨B,hb,hbq,b,hf',hi⟩ := combine_two_modes (evalRows masks) (rows s G)
    s _ _ _ _ _ _ _ (g.classPrice F G s) _ _ S l r hf (fun _ _ => g.bill_nn _) dues bind auth
  let U := rows s B ⊔ rows s G
  let v := fun i => if b i then l i else r i
  have hx : g.bill (zone F s (rows s G)) + (∑ i ∈ B, g.classPrice F G s i)
       ≤ g.bill (zone F s U) :=
    g.redeem F s _ B s (fun _ hi' => trace.live _ (hb hi'))
      (trace.simple.mono (fun _ h' => hb h'))
  obtain ⟨h1,h2⟩ := independent_residues hi
  have hy := g.redeem F s U S v h1 h2
  have hz : ∑ i ∈ S, q i ≤ ∑ i ∈ S, g.bill (classIDs F s U (v i)) := by
    apply sum_le_sum
    intro i hi'
    apply le_trans _ (g.side_included F s U (v i))
    unfold v
    split
    · exact left i hi'
    · exact right i hi'
  obtain ⟨H,hsub,hc,hcost⟩ := g.can_redeem hr hp hf'
  refine ⟨H,hsub,hc,?_⟩
  change g.bill H + g.bill (zone F s (rows v S ⊔ U)) ≤ _ at hcost
  linarith only [hx,hy,hz,hbq,hcost]

end
end R67.Net
