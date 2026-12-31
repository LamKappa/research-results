import RP.SF165.Stop.Channel

/-! Real net credit of a cut whose near side has the designated
winner x. Group equality is tested on the whole old cut system. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {b t u : ℚ}

namespace Scan
variable {a : Scan V I} {n m : ℕ}

omit [DecidableEq V] [DecidableEq I] in
theorem part_fee {u : ℚ} (hu : 0 ≤ u) (ha : Apart s T B) (hb : B ⊆ A)
    (hx : ∀ v ∈ A, Same s T v x → p v ≤ u) :
    (∑ v ∈ B, p v) ≤ u + ∑ v ∈ B.filter (fun v => ¬Same s T v x), p v := by
  let H := B.filter fun v => Same s T v x
  have h1 : H.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv y hy
    exact ha _ (mem_filter.mp hv).1 _ (mem_filter.mp hy).1
      ((mem_filter.mp hv).2.trans (mem_filter.mp hy).2.symm)
  have hp : (∑ v ∈ H, p v) ≤ u := by
    have hm : (∑ v ∈ H, p v) ≤ peak p H := peak_one _ (Subset.refl _) h1
    exact hm.trans (peak_le hu fun _ hv => hx _ (hb (mem_filter.mp hv).1) (mem_filter.mp hv).2)
  exact (sum_filter_add_sum_filter_not B (fun v => Same s T v x) p).symm.trans_le
    (add_le_add hp le_rfl)

omit [DecidableEq V] [DecidableEq I] in
theorem PathCut.saving (h : PathCut s E A q w x y b T)
    (hl : ∀ v ∈ A, p v ≤ q v) (hp : 0 ≤ p x)
    (hx : ∀ v ∈ A, Same s T v x → p v ≤ p x) :
    b - p x ≤ gain s A p w T := by
  obtain ⟨B,hb,ha,he⟩ := pick s T A p
  let H := B.filter (fun v => ¬Same s T v x)
  let K := H.filter (fun v => ¬Same s T v y)
  have hH : H ⊆ B := filter_subset _ _
  have hK : K ⊆ H := filter_subset _ _
  have h1 : (∑ v ∈ B, p v) ≤ p x + ∑ v ∈ H, p v := part_fee hp ha hb hx
  have h2 : (∑ v ∈ H, p v) ≤ peak p A + ∑ v ∈ K, p v :=
    part_fee (x:=y) (peak_nn ..) (ha.sub hH) (hH.trans hb) (fun _ hv _ => le_peak _ hv)
  have h3 := h.pays K (hK.trans (hH.trans hb)) (ha.sub (hK.trans hH))
    (fun _ hv => (mem_filter.mp (hK hv)).2) (fun _ hv => (mem_filter.mp hv).2)
  have h4 : (∑ v ∈ K, p v) ≤ ∑ v ∈ K, q v := sum_le_sum fun _ hv => hl _ (hb (hH (hK hv)))
  unfold gain
  linarith only [h1,h2,h3,h4,he]

end Scan

end
end R65.Stop.Cut
