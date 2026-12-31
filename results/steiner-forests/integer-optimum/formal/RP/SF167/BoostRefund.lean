import RP.SF167.BoostSelect
import RP.SF167.WideRefund
import RP.SF167.Refund
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
open Contacts
variable {V E D T R ι : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
  [Fintype D] [Fintype ι] [DecidableEq T] (g : Net V E D)
variable {P F Q : Finset E} {s : E → Mask D}


theorem boost_refund {O : Type} [LinearOrder O] (hr : g.Routing P F s)
    {masks : ι → Mask D} (hp : ∀ j, g.realizes P Q (masks j))
    {G A : Finset E} {DuesSet : Finset R} {lo : R → E} {part : R → Finset E}
    {marked : Finset E} {ord : E → O} {y m : R → ℚ}
    (live : ∀ i ∈ A, shortRow s G i ≠ 0) (simple : Set.InjOn (shortRow s G) A)
    (hf : Wide.Data (shortRow s G) (g.owner P F) A marked DuesSet part lo ord)
    (dues : Wide.Schedule DuesSet part lo marked (g.classPrice F G s) y m)
    (n : R → ℚ) (ha : ∀ j ∈ DuesSet,n j ≤ Wide.bonus (m j))
    (hv : Wide.Public (shortRow s G) DuesSet part lo)
    (S : Finset T) (l r : T → Mask D) (q : T → ℚ)
    (left : ∀ i ∈ S, q i ≤ g.bill (F.filter fun e => s e = l i))
    (right : ∀ i ∈ S, q i ≤ g.bill (F.filter fun e => s e = r i))
    (privateKey : ∀ i ∈ S, ∃ d, (l i+r i) d ≠ 0 ∧
      (∀ j ∈ S, j ≠ i → (l j+r j) d = 0) ∧
      ∀ x ∈ rows (Wide.whole s part) DuesSet ⊔ rows s G, x d = 0)
    (auth : faithful (evalRows masks) (rows (fun i => l i+r i) S ⊔
      (rows (Wide.whole s part) DuesSet ⊔ rows s G))) :
    ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
      g.bill H + g.bill (zone F s (rows s G)) +
        (∑ j ∈ DuesSet, n j*y j)/4 + (∑ i ∈ S, q i) ≤ g.bill F := by
  have bind := private_keys (rows (Wide.whole s part) DuesSet ⊔ rows s G)
    (fun i => l i+r i) S privateKey
  obtain ⟨B,hb,hbq,b,hf',hi⟩ := Wide.boost_combine (evalRows masks) (rows s G)
    s _ _ _ _ _ _ _ (g.classPrice F G s) _ _ S l r hf (fun _ _ => g.bill_nn _) dues n ha hv bind auth
  let U := rows s B ⊔ rows s G
  let v := fun i => if b i then l i else r i
  have hx : g.bill (zone F s (rows s G)) + (∑ i ∈ B, g.classPrice F G s i)
       ≤ g.bill (zone F s U) :=
    g.redeem F s _ B s (fun _ hi' => live _ (hb hi'))
      (simple.mono (fun _ h' => hb h'))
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
