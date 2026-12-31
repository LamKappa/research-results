import RP.SF167.WideBill
import RP.SF167.VisibleLink
import RP.SF167.ThirdRefund
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {part : R → Finset E} {m : R → ℚ}
    {lead : Finset V → Mask D}

variable [DecidableEq V] [Fintype D] {X ι : Type} [DecidableEq X] [Fintype ι]
  {Q : Finset E} {masks : ι → Mask D}

/-- No dependence of the one-side price on the side chosen by elimination. -/
theorem third_invoice [Nonempty E]
    (h : g.Minimal P F) (hr : g.Routing P F s)
    (hp : ∀ j, g.realizes P Q (masks j))
    (price : g.Funded P Z A)
    (hg : G ⊆ F)
    (c : g.Many P F s Z T part m lead) (sub : T ⊆ A)
    {hist : History E}
    (he : Hierarchy.Exposed g P hist (rows s G))
    (shown : ∀ i ∈ T,g.word Z i ∈ g.labels P hist)
    (n : R → ℚ)
    (ha' : ∀ j ∈ alive T part G s,n j ≤ (4/3))
    (S : Finset X) (l r : X → Mask D) (K : X → Finset R)
    (hK : ∀ x ∈ S, K x ⊆ A)
    (hsides : ∀ x ∈ S, ∀ i ∈ K x, ∀ v ∈ ({l x,r x} : Finset (Mask D)),
      ∃ e ∈ F, s e = v ∧ g.jump (Z i).cut e ≠ 0)
    (privateKey : ∀ i ∈ S, ∃ d, (l i+r i) d ≠ 0 ∧
      (∀ j ∈ S, j ≠ i → (l j+r j) d = 0) ∧
      ∀ x ∈ rows (fun i => g.sig (Z i).cut) T ⊔ rows s G, x d = 0)
    (auth : faithful (evalRows masks) (rows (fun i => l i+r i) S ⊔
      (rows (fun i => g.sig (Z i).cut) T ⊔ rows s G))) :
    ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
      g.bill H + g.bill (zone F s (rows s G)) + (∑ j ∈ alive T part G s, n j*(Z j).len)/4 +
      (∑ i ∈ S, ∑ j ∈ K i, (Z j).len) ≤ g.bill F := by
  obtain ⟨lo,hdat,hsched⟩ := c.account h hr hg price sub
  let L := coreParts F G s part
  let B := alive T part G s
  let base := rows (fun i => g.sig (Z i).cut) T ⊔ rows s G
  have hh : rows (Wide.whole s L) B ⊔ rows s G ≤ base :=
    sup_le (c.links h hr hg) le_sup_right
  have ha : faithful (evalRows masks)
      (rows (fun i => l i+r i) S ⊔ (rows (Wide.whole s L) B ⊔ rows s G)) :=
    auth.sub (sup_le_sup le_rfl hh)
  have hk : ∀ i ∈ S, ∃ d, (l i+r i) d ≠ 0 ∧
      (∀ j ∈ S, j ≠ i → (l j+r j) d = 0) ∧
      ∀ x ∈ rows (Wide.whole s L) B ⊔ rows s G, x d = 0 := by
    intro i hi
    obtain ⟨d,h1,h2,h3⟩ := privateKey _ hi
    exact ⟨d,h1,h2,fun x hx => h3 x (hh hx)⟩
  have paySide (i : X) (hi : i ∈ S) (v : Mask D) (hv : v ∈ ({l i,r i} : Finset (Mask D))) :
      ∑ j ∈ K i, (Z j).len ≤ g.bill (F.filter fun e => s e = v) := by
    apply g.funded_assign price (hK i hi)
    intro j hj
    obtain ⟨e,he,hv',hq⟩ := hsides _ hi _ hj _ hv
    exact ⟨e,mem_filter.mpr ⟨he,hv'⟩,hq⟩
  have hv : Wide.Public (shortRow s G) B L lo :=
    Wide.public_of_cuts hdat (reps_inj _ _) he (fun j hj =>
      ⟨_,shown _ (mem_filter.mp hj).1,c.public_row h hr hg hj⟩)
  obtain ⟨H,hsub,hF,hw⟩ := g.third_refund hr hp (fun _ h' => reps_nonzero h') (reps_inj _ _)
    hdat hsched n ha' hv S l r (fun i => ∑ j ∈ K i, (Z j).len)
    (fun i hi => paySide i hi _ (by simp)) (fun i hi => paySide i hi _ (by simp)) hk ha
  exact ⟨H,hsub,hF,hw⟩

end
end R67.Net
