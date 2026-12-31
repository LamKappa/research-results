import RP.SF167.Private
/-! All words are priced before a particular simultaneous action is chosen.
Only the rows authenticated by that one action are then redeemed. -/
namespace R67.Net
open Finset Module Submodule
noncomputable section
open scoped Classical

variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype D] [DecidableEq R]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {a b : R → E} {m : R → ℚ}
    {τ : Finset V → ℚ} {lead : Finset V → Mask D}

def word (g : Net V E D) (Z : R → Stamp V) (i : R) := g.sig (Z i).cut
def duration (Z : R → Stamp V) (i : R) := (Z i).len

/-- A physical occurrence certificate, with no reference to the actions
for which simultaneous refunds will subsequently have to be proved. -/
structure LedgerRows (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (Z : R → Stamp V) (A U T : Finset R)
    (a b : R → E) (m : R → ℚ) (τ : Finset V → ℚ) (lead : Finset V → Mask D)
    (K : Mask D → Finset R) (l r : Mask D → Mask D) : Prop where
  price : g.Funded P Z A
  su : U ⊆ A
  st : T ⊆ A
  dis : Disjoint U T
  single : ∀ i ∈ U, ∃ e ∈ F, g.jump (Z i).cut e ≠ 0 ∧ s e = g.word Z i
  cn : g.LateCross P F s Z T a b m τ lead
  nm : ∀ i ∈ T, 0 ≤ m i
  hit : ∀ j, K j ⊆ fiber A (g.word Z) j
  exclusive : ∀ j, (K j).Nonempty → ∀ i ∈ U, g.word Z i ≠ j
  split : ∀ j, (K j).Nonempty → l j + r j = j
  side : ∀ j, ∀ i ∈ K j, ∀ v ∈ ({l j,r j} : Finset (Mask D)),
      ∃ e ∈ F, s e = v ∧ g.jump (Z i).cut e ≠ 0

namespace LedgerRows
variable {K : Mask D → Finset R} {l r : Mask D → Mask D}
    (h : g.LedgerRows P F s Z A U T a b m τ lead K l r)
include h

omit [DecidableEq V] [DecidableEq R] in
theorem present {j : Mask D} (hj : (K j).Nonempty) : j ≠ 0 := by
  obtain ⟨i,hi⟩ := hj
  obtain ⟨ha,eq⟩ := mem_filter.mp (h.hit _ hi)
  rw [← eq]
  exact h.price.active _ ha

omit [DecidableEq V] [DecidableEq R] in
theorem range_pay (key : Mask D → D) (j : Mask D) :
    0 ≤ letterPay A U T (g.word Z) (duration Z) m key K j ∧
    letterPay A U T (g.word Z) (duration Z) m key K j ≤
      ∑ i ∈ fiber A (g.word Z) j, (Z i).len := by
  refine pay_bounds key K j h.su h.st h.dis (fun i _ => (Z i).pos.le)
    (fun i hi => ⟨h.nm _ hi,h.cn.cap _ hi⟩) (h.hit j) ?_
  intro i hi hu
  exact h.exclusive j ⟨_,hi⟩ i hu (mem_filter.mp (h.hit _ hi)).2

omit [DecidableEq V] [DecidableEq R] in
theorem single_set (U' : Finset R) (hu : U' ⊆ U) :
    ∃ G ⊆ F, (∀ j ∈ U', ∃ e ∈ G, g.jump (Z j).cut e ≠ 0) ∧
      rows s G ≤ rows (g.word Z) U' := by
  let G := F.filter fun e => ∃ i ∈ U', s e = g.word Z i
  refine ⟨G,filter_subset _ _,?_,?_⟩
  · intro i hi
    obtain ⟨e,he,hj,he'⟩ := h.single i (hu hi)
    exact ⟨e,mem_filter.mpr ⟨he,i,hi,he'⟩,hj⟩
  · apply rows_le.mpr
    intro e he
    obtain ⟨i,hi,he'⟩ := (mem_filter.mp he).2
    rw [he']
    exact row_mem _ hi

variable {ι : Type} [Fintype ι]

/-- The (P4) payout is independent of which purchases are made and of
which columns collide. The residual is contained in parent material. -/
theorem all_actions [Nonempty D] (hf : g.Minimal P F) (hr : g.Routing P F s) :
    ∃ key : Mask D → D,
    (∀ j, j ≠ 0 → j (key j) ≠ 0 ∧ ∀ d, j d ≠ 0 →
       timeOn A (g.word Z) (duration Z) d ≤ timeOn A (g.word Z) (duration Z) (key j)) ∧
    ∀ (Q : Finset E) (masks : ι → Mask D) (L : Finset (Mask D)),
      (∀ i, g.realizes P Q (masks i)) →
      faithful (evalRows masks) (rows id L) →
      ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧
        g.bill H + (∑ j ∈ L, letterPay A U T (g.word Z) (duration Z) m key K j) ≤ g.bill F := by
  let w := g.word Z
  let y := duration Z
  obtain ⟨key,hkey⟩ := best_key A w y
  refine ⟨key,hkey,?_⟩
  intro Q masks L hq ha
  let S := reserveSet A T w y m key K L
  let u' := spare (counted U w L) w S key
  let t' := spare (counted T w L) w S key
  let W := rows w t' ⊔ rows w u'
  have hy : ∀ i ∈ A, 0 ≤ y i := fun i _ => (Z i).pos.le
  have hs : ∀ j ∈ S, (K j).Nonempty := fun _ hj => reserve_pos h.st hy h.nm hj
  have hn : ∀ j, (K j).Nonempty → j (key j) ≠ 0 := fun j he => (hkey j (h.present he)).1
  have hsp : ∀ i ∈ S, l i + r i = i := fun _ hi => h.split _ (hs _ hi)
  have hu : u' ⊆ U := spare_subset.trans (filter_subset _ _)
  have ht : t' ⊆ T := spare_subset.trans (filter_subset _ _)
  have hl : W ≤ rows id L := by
    apply sup_le <;> apply rows_le.mpr <;> intro i hi <;>
      exact row_mem id (mem_filter.mp (mem_filter.mp hi).1).2
  obtain ⟨G,hg,hg',gg⟩ := h.single_set _ hu
  have hg0 : rows w t' ⊔ rows s G ≤ W := sup_le_sup le_rfl gg
  have hon : faithful (evalRows masks) (rows (fun i => l i+r i) S ⊔ (rows w t' ⊔ rows s G)) := by
    apply ha.sub
    refine sup_le ?_ (hg0.trans hl)
    apply rows_le.mpr
    intro i hi
    rw [hsp _ hi]
    exact row_mem id (mem_filter.mp hi).1
  have priv : ∀ i ∈ S, ∃ d, (l i+r i) d ≠ 0 ∧
      (∀ j ∈ S, j ≠ i → (l j+r j) d = 0) ∧
      ∀ x ∈ rows w t' ⊔ rows s G, x d = 0 := by
    intro i hi
    refine ⟨key i,?_,?_,?_⟩
    · rw [hsp _ hi]
      exact hn _ (hs _ hi)
    · intro j hj hne
      rw [hsp _ hj]
      exact two_winners h.st hy h.nm h.hit hn
        (fun x he => (hkey x (h.present he)).2) hj hi hne
    · have hw : W ≤ (LinearMap.proj (R:=Bit) (φ:=fun _ : D => Bit) (key i)).ker := by
        apply sup_le <;> apply rows_le.mpr <;> intro j hj <;>
          exact (mem_filter.mp hj).2 i hi
      exact fun _ hx => hw (hg0 hx)
  have hp := after_conflicts key K L h.su h.st h.dis hy
    (fun i hi => ⟨h.nm i hi,h.cn.cap i hi⟩) hn h.exclusive
  obtain ⟨H,hsub,hcomp,hc⟩ := residual_invoice hf hr hq h.price (hu.trans h.su)
    (Disjoint.mono hu ht h.dis) hg' hg (h.cn.mono ht) (ht.trans h.st)
    S l r K (fun i _ => (h.hit i).trans (filter_subset _ _)) (fun i _ => h.side i) priv hon
  refine ⟨H,hsub,hcomp,?_⟩
  change g.bill H + (∑ i ∈ u', y i) + (∑ i ∈ t', m i*y i)/4 +
    (∑ i ∈ S, ∑ j ∈ K i, y j) ≤ g.bill F at hc
  change (∑ j ∈ L, letterPay A U T w y m key K j) ≤ (∑ i ∈ u', y i) +
    (∑ i ∈ t', m i*y i)/4 + ∑ i ∈ S, ∑ j ∈ K i, y j at hp
  exact (add_le_add_right hp _).trans (by rw [← add_assoc,← add_assoc]; exact hc)

end LedgerRows
end
end R67.Net
