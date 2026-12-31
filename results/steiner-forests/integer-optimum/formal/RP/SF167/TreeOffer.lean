import RP.SF167.TreeInstance
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}

open R67.Split

structure TreeOffer (F M : Finset E) (U : Finset V) (p d : V → ℚ) : Prop where
  under : ∀ x ∈ U, 0 ≤ d x ∧ d x ≤ p x
  total : peak p U + (g.bill (g.partEdges F F U) + g.bill (g.partEdges F M U))/2 ≤ ∑ v ∈ U, d v
  returns : ∀ S ⊆ U, S.Nonempty → ∃ R ⊆ g.partEdges F F U, ∃ a ∈ U,
    ∀ B ⊆ U, Untouched (g.face F a) R S B →
      (∑ v ∈ S, d v) - peak d S + (∑ v ∈ B, p v) ≤ g.bill R

theorem old_tree_prices (hu : U ∈ g.parts F) (hf : g.Stable F p)
    (hm : M ⊆ F) (hw : g.Marked M p) : ∃ d, g.TreeOffer F M U p d := by
  obtain ⟨a,ha,he⟩ := peak_owner hf.nn (g.nonempty_part hu)
  obtain ⟨X,d,h⟩ := generate (g.physical_split hu hf ha he hm hw)
  refine ⟨d,?_,?_,?_⟩
  · intro v hv
    refine ⟨h.pos v,?_⟩
    by_cases hx : v ∈ live U p
    · exact h.bound _ hx
    · rw [h.absent v (fun h' => hx (h.winners h'))]
      exact hf.nn _
  · have hb (I : Finset E) : g.bill I = ∑ e ∈ live I g.cost, g.cost e :=
      sum_surviving (fun _ _ => g.nn _)
    rw [← he,hb,hb]
    exact h.total.trans (sum_le_sum_of_subset_of_nonneg (live_sub _ _)
      (fun v _ _ => h.pos v))
  · intro S _ hn
    obtain ⟨R,hr,hb⟩ := return_all h hf.nn hn
    exact ⟨R,hr.trans (live_sub _ _),a,ha,hb⟩

omit [Fintype V] [DecidableEq V] in
theorem peak_congr {f f' : V → ℚ} (h : ∀ v ∈ S, f v = f' v) :
    peak f S = peak f' S := by
  have he : S.image f = S.image f' := image_congr h
  simp only [peak,he]

theorem tree_change {d' : V → ℚ} (h : g.TreeOffer F M U p d)
    (hd : ∀ v ∈ U, d v = d' v) : g.TreeOffer F M U p d' := by
  refine ⟨fun v hv => by rw [← hd v hv]; exact h.under v hv,?_,?_⟩
  · rw [← sum_congr rfl hd]
    exact h.total
  · intro S hs hn
    have eq (v) (hv : v ∈ S) := hd v (hs hv)
    rw [← sum_congr rfl eq,← peak_congr eq]
    exact h.returns S hs hn

def Prices (F M : Finset E) (p d : V → ℚ) := ∀ U ∈ g.parts F, g.TreeOffer F M U p d

theorem forest_prices (hf : g.Stable F p) (hm : M ⊆ F) (hw : g.Marked M p) :
    ∃ d, g.Prices F M p d := by
  have hx (U : Finset V) : ∃ d, U ∈ g.parts F → g.TreeOffer F M U p d := by
    by_cases hu : U ∈ g.parts F
    · obtain ⟨f,hf⟩ := g.old_tree_prices hu hf hm hw
      exact ⟨f,fun _ => hf⟩
    · exact ⟨fun _ => 0,fun h => (hu h).elim⟩
  choose f hf' using hx
  refine ⟨fun v => f (g.block F v) v,?_⟩
  intro U hu
  apply g.tree_change (hf' _ hu)
  intro v hv
  rw [← (g.eq_of_in_part hu v).mp hv]

theorem prices_bound (h : g.Prices F M p d) (x : V) : 0 ≤ d x ∧ d x ≤ p x :=
  (h _ (g.mem_parts F x)).under _ (g.block_self _ _)

theorem prices_total (h : g.Prices F M p d) :
    g.rent F p + (g.bill F + g.bill M)/2 ≤ ∑ v, d v := by
  have hh := sum_le_sum (fun U hu => (h U hu).total)
  simp only [div_eq_mul_inv] at hh ⊢
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,g.owned_bill,g.owned_bill,g.sum_all_parts] at hh
  exact hh

end
end R67.Net
