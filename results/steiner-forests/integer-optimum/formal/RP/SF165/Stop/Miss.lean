import RP.SF165.Stop.Search

/-! Account for masked low prices at most once in the original scale. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F : Finset E} {L B S : Finset V} {x y : V}
    {p q : V → ℚ} {a b σ : ℚ}

namespace Shop
open Band
variable [Fintype V] [QCode V] [QCode E]
    {m : Shop V} {w : Lot V E} {u : V} {k : ℕ}

theorem panel_empty (h : m.select g N k q = none)
    {u x y : V} (hu : u ∈ m.origin) (hx : x ∈ m.origin) (hy : y ∈ m.origin)
    (ht : m.pinOK u (m.prize x) (m.prize y)) :
    Leaf.test g N (m.screen q u (m.prize x) (m.prize y)) m.prize q u
      (m.fee (m.prize x) (m.prize y)) k = ∅ := by
  have hn : m.choices g N k q = ∅ := by simpa using List.head?_eq_none_iff.mp h
  have hz : (u,x,y) ∈ m.tags := mem_filter.mpr
    ⟨mem_product.mpr ⟨hu,mem_product.mpr ⟨hx,hy⟩⟩,ht⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  have hc : m.sell (m.prize x) (m.prize y) r ∈ m.choices g N k q :=
    mem_biUnion.mpr ⟨(u,x,y),hz,mem_image_of_mem _ hr⟩
  rw [hn] at hc
  exact notMem_empty _ hc

theorem missed (hm : m.Ok) (hq : ∀ v ∈ m.keys, q v ≤ m.prize v)
    (hk : Enough shifts k) (h : m.select g N k q = none) : m.Miss g N q := by
  intro w hw
  rcases w.1.2.eq_empty_or_nonempty with he|hs
  · rw [he,sum_empty,sum_empty,mul_zero,add_zero]
    exact ask_nn hm hw
  obtain ⟨u,hu,x,hx,y,hy,hp,hf,hc⟩ := one_pin hm hw hs
  let R := m.screen q u (m.prize x) (m.prize y)
  let B := w.1.2 ∩ R
  have hR : R ⊆ m.keys := filter_subset _ _
  have hb : B ⊆ w.1.2 := inter_subset_left
  have hL : B ⊆ R := inter_subset_right
  have h₁ := Leaf.test_bound hm.nn (fun _ he => hq _ (hR he))
    (fun _ he => hm.pos _ (hR he)) hk (panel_empty h hu hx hy hp)
    hw.items hL (fun _ hv => (hf _ (hb hv)).1) (fee_nn hm hp.1 hp.2.1)
  have h₂ : (∑ v ∈ w.1.2 \ B, q v) ≤ Cfg.h*(∑ v ∈ w.1.2 \ B, m.prize v) := by
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    obtain ⟨hs',hn⟩ := mem_sdiff.mp hv
    exact (lt_of_not_ge (fun hd => hn (mem_inter.mpr ⟨hs',
      mem_filter.mpr ⟨hw.keys hs',(hf _ hs').2,hd⟩⟩))).le
  have h₃ : (∑ v ∈ B, m.prize v) ≤ ∑ v ∈ w.1.2, m.prize v := value_mono hm.nn hb
  rw [sum_sdiff_eq_sub hb,sum_sdiff_eq_sub hb] at h₂
  have h₄ := mul_le_mul_of_nonneg_left h₃ Cfg.h_pos.le
  change (∑ v ∈ B, q v) ≤ g.bill w.1.1 +
    m.fee (m.prize x) (m.prize y) + 4*Cfg.h*(∑ v ∈ B, m.prize v) at h₁
  unfold ask
  have h₅ := mul_nonneg Cfg.h_pos.le (sum_nonneg (s:=w.1.2) (f:=m.prize) (fun _ _ => hm.nn _))
  linarith only [h₁,h₂,h₄,h₅,hc]

end Shop

end
end R65.Stop
