import RP.SF167.TierPhysical
namespace R67.Net
noncomputable section
open Finset Submodule Contacts
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {a b : R → E} {m : R → ℚ}
    {lead : Finset V → Mask D}


namespace TaggedPairs
variable (c : g.TaggedPairs P F s Z T a b m lead)
include c

theorem links :
    rows (pairSum s (representative F G s a) (representative F G s b)) (livePairs T a b G s)
      ≤ rows (fun i => g.sig (Z i).cut) T ⊔ rows s G := by
  apply rows_le.mpr
  intro j hj
  have ht := (mem_filter.mp hj).1
  let U := rows s G
  have hx : s (representative F G s a j) - s (a j) ∈ U :=
    (Submodule.Quotient.eq U).mp (repr_spec (shortRow s G) (c.left j ht).1).2
  have hy : s (representative F G s b j) - s (b j) ∈ U :=
    (Submodule.Quotient.eq U).mp (repr_spec (shortRow s G) (c.right j ht).1).2
  apply Submodule.mem_sup.mpr
  refine ⟨_,row_mem _ ht,_,U.add_mem hx hy,?_⟩
  change g.sig (Z j).cut + _ = _
  rw [← c.letter _ ht]
  unfold pairSum
  abel

theorem vanished {i : R} (hi : i ∈ T) (hz : i ∉ livePairs T a b G s) :
    ∃ e ∈ zone F s (rows s G), g.jump (Z i).cut e ≠ 0 := by
  by_cases h0 : shortRow s G (a i) = 0
  · exact ⟨_,zone_in.mpr ⟨(c.left _ hi).1,zero_class.mp h0⟩,(c.left _ hi).2⟩
  · have h1 : shortRow s G (b i) = 0 := by
      by_contra hh
      exact hz (mem_filter.mpr ⟨hi,h0,hh⟩)
    exact ⟨_,zone_in.mpr ⟨(c.right _ hi).1,zero_class.mp h1⟩,(c.right _ hi).2⟩


variable [DecidableEq R]

theorem charge_vanished (price : g.Funded P Z A) (sub : T ⊆ A)
    (sing : U ⊆ A) (dis : Disjoint U T)
    (hu : ∀ j ∈ U, ∃ e ∈ G, g.jump (Z j).cut e ≠ 0) (hg : G ⊆ F) :
    (∑ j ∈ U, (Z j).len) + (∑ j ∈ T, m j*(Z j).len)/4 ≤
      g.bill (zone F s (rows s G)) + (∑ j ∈ livePairs T a b G s, m j*(Z j).len)/4 := by
  let B := livePairs T a b G s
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
  have h0 := sum_sdiff (f:=fun j => m j*(Z j).len) hb
  have h1 : (∑ j ∈ T \ B, m j*(Z j).len) ≤ 4*(∑ j ∈ T \ B, (Z j).len) := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (c.cap _ (mem_sdiff.mp hj).1) (Z j).pos.le
  change _ ≤ _ + (∑ j ∈ B, m j*(Z j).len)/4
  linarith only [hc,h0,h1]

end TaggedPairs

variable [DecidableEq V] [Fintype D] {X ι : Type} [DecidableEq X] [Fintype ι]
  {Q : Finset E} {masks : ι → Mask D}

/-- No dependence of the one-side price on the side chosen by elimination. -/
theorem paid_invoice
    (h : g.Minimal P F) (hr : g.Routing P F s)
    (hp : ∀ j, g.realizes P Q (masks j))
    (price : g.Funded P Z A)
    (sing : U ⊆ A) (dis : Disjoint U T)
    (hu : ∀ j ∈ U, ∃ e ∈ G, g.jump (Z j).cut e ≠ 0) (hg : G ⊆ F)
    (c : g.TaggedPairs P F s Z T a b m lead) (sub : T ⊆ A)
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
      g.bill H + (∑ j ∈ U, (Z j).len) + (∑ j ∈ T, m j*(Z j).len)/4 +
      (∑ i ∈ S, ∑ j ∈ K i, (Z j).len) ≤ g.bill F := by
  obtain ⟨a,b,c,ho⟩ := c.ordered G
  let L := representative F G s a
  let R' := representative F G s b
  let B := livePairs T a b G s
  let base := rows (fun i => g.sig (Z i).cut) T ⊔ rows s G
  have hh : rows (pairSum s L R') B ⊔ rows s G ≤ base :=
    sup_le c.links le_sup_right
  have ha : faithful (evalRows masks)
      (rows (fun i => l i+r i) S ⊔ (rows (pairSum s L R') B ⊔ rows s G)) :=
    auth.sub (sup_le_sup le_rfl hh)
  have hk : ∀ i ∈ S, ∃ d, (l i+r i) d ≠ 0 ∧
      (∀ j ∈ S, j ≠ i → (l j+r j) d = 0) ∧
      ∀ x ∈ rows (pairSum s L R') B ⊔ rows s G, x d = 0 := by
    intro i hi
    obtain ⟨d,h1,h2,h3⟩ := privateKey _ hi
    exact ⟨d,h1,h2,fun x hx => h3 x (hh hx)⟩
  have paySide (i : X) (hi : i ∈ S) (v : Mask D) (hv : v ∈ ({l i,r i} : Finset (Mask D))) :
      ∑ j ∈ K i, (Z j).len ≤ g.bill (F.filter fun e => s e = v) := by
    apply g.funded_assign price (hK i hi)
    intro j hj
    obtain ⟨e,he,hv',hq⟩ := hsides _ hi _ hj _ hv
    exact ⟨e,mem_filter.mpr ⟨he,hv'⟩,hq⟩
  obtain ⟨H,hsub,hF,hw⟩ := g.tier_refund hr hp (fun _ h' => reps_nonzero h') (reps_inj _ _)
    (c.traced ho h hr hg) (c.cost ho h hr hg price sub) S l r (fun i => ∑ j ∈ K i, (Z j).len)
    (fun i hi => paySide i hi _ (by simp)) (fun i hi => paySide i hi _ (by simp)) hk ha
  have hi := c.charge_vanished price sub sing dis hu hg
  exact ⟨H,hsub,hF,by linarith only [hw,hi]⟩

end
end R67.Net
