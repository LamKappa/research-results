import RP.SF167.WideBill
import RP.SF167.VisibleLink
import RP.SF167.BoostRefund
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {part : R → Finset E} {m : R → ℚ}
    {lead : Finset V → Mask D}

namespace Many
variable (c : g.Many P F s Z T part m lead)
include c
variable [DecidableEq R]

theorem charge_virtual (n : R → ℚ) (hcap : ∀ j ∈ T,n j ≤ 4) (price : g.Funded P Z A) (sub : T ⊆ A)
    (sing : U ⊆ A) (dis : Disjoint U T)
    (hu : ∀ j ∈ U, ∃ e ∈ G, g.jump (Z j).cut e ≠ 0) (hg : G ⊆ F) :
    (∑ j ∈ U, (Z j).len) + (∑ j ∈ T, n j*(Z j).len)/4 ≤
      g.bill (zone F s (rows s G)) + (∑ j ∈ alive T part G s, n j*(Z j).len)/4 := by
  let B := alive T part G s
  have hb : B ⊆ T := filter_subset _ _
  have hs : U ∪ (T \ B) ⊆ A := union_subset sing (sdiff_subset.trans sub)
  have hx : ∀ j ∈ U ∪ (T \ B), ∃ e ∈ zone F s (rows s G), g.jump (Z j).cut e ≠ 0 := by
    intro j hj
    rcases mem_union.mp hj with h'|h'
    · obtain ⟨e,he,hj'⟩ := hu j h'
      exact ⟨e,zone_in.mpr ⟨hg he,row_mem s he⟩,hj'⟩
    · exact c.vanished (mem_sdiff.mp h').1 (mem_sdiff.mp h').2
  have hc := g.funded_assign price hs _ hx
  rw [sum_union (Disjoint.mono_right sdiff_subset dis)] at hc
  have h0 := sum_sdiff (f:=fun j => n j*(Z j).len) hb
  have h1 : (∑ j ∈ T \ B, n j*(Z j).len) ≤ 4*(∑ j ∈ T \ B, (Z j).len) := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (hcap _ (mem_sdiff.mp hj).1) (Z j).pos.le
  change _ ≤ _ + (∑ j ∈ B, n j*(Z j).len)/4
  linarith only [hc,h0,h1]

end Many

variable [DecidableEq V] [Fintype D] {X ι : Type} [DecidableEq X] [Fintype ι]
  {Q : Finset E} {masks : ι → Mask D}

/-- No dependence of the one-side price on the side chosen by elimination. -/
theorem boost_invoice [Nonempty E]
    (h : g.Minimal P F) (hr : g.Routing P F s)
    (hp : ∀ j, g.realizes P Q (masks j))
    (price : g.Funded P Z A)
    (sing : U ⊆ A) (dis : Disjoint U T)
    (hu : ∀ j ∈ U, ∃ e ∈ G, g.jump (Z j).cut e ≠ 0) (hg : G ⊆ F)
    (c : g.Many P F s Z T part m lead) (sub : T ⊆ A)
    {hist : History E}
    (he : Hierarchy.Exposed g P hist (rows s G))
    (shown : ∀ i ∈ T,g.word Z i ∈ g.labels P hist)
    (n : R → ℚ) (hc : ∀ j ∈ T,n j ≤ 4)
    (ha' : ∀ j ∈ alive T part G s,n j ≤ Wide.bonus (m j))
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
      g.bill H + (∑ j ∈ U, (Z j).len) + (∑ j ∈ T, n j*(Z j).len)/4 +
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
  obtain ⟨H,hsub,hF,hw⟩ := g.boost_refund hr hp (fun _ h' => reps_nonzero h') (reps_inj _ _)
    hdat hsched n ha' hv S l r (fun i => ∑ j ∈ K i, (Z j).len)
    (fun i hi => paySide i hi _ (by simp)) (fun i hi => paySide i hi _ (by simp)) hk ha
  have hi := c.charge_virtual n hc price sub sing dis hu hg
  exact ⟨H,hsub,hF,by linarith only [hw,hi]⟩

end
end R67.Net
