import RP.SF165.Stop.Paid

/-! At the end, additional identifications in the trial graph only
reduce the rent of declared classes. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] {p q : V → ℚ} {x y : V}


namespace Domain
variable {d : Domain V E D} {s : State V E} {t : ℕ}
    {L : List (Contract V E)} {w : Contract V E}

omit [Fintype V] [QCode V] in
theorem Sound.paid_access (hs : d.Sound s) (hw : d.g.jobGraph.walk s.2.1 x y) :
    d.g.walk s.1.1 x y :=
  d.g.walk_iff_cut.mpr fun _ hl => d.g.jobGraph.walk_const hw
    (fun e he => d.g.walk_const (hs.connects e he) hl)

theorem covered_sum (hs : d.Sound s) {A : Finset V} (ha : d.g.independent s.1.1 A) :
    (∑ v ∈ A ∩ s.1.2, s.2.2 v) ≤ d.low s := by
  have hk (v : V) (hv : v ∈ A ∩ s.1.2) : d.g.jobGraph.walk s.2.1 v (d.who s v) :=
    (Lead.leader_ok _ _ d.p (mem_inter.mp hv).2).2.1
  have hi : Set.InjOn (d.who s) (A ∩ s.1.2 : Finset V) := by
    intro x hx y hy he
    have hh := hk x hx
    rw [he] at hh
    exact ha _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 (hs.paid_access
      (d.g.jobGraph.walk_trans hh (d.g.jobGraph.walk_symm (hk y hy))))
  refine sum_le_sum_of_injOn (d.who s) hi ?_ ?_ (fun _ _ _ => peak_nn ..)
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact Lead.member d.g.jobGraph _ _ (mem_inter.mp hu).2
  intro v hv
  exact le_peak s.2.2 (mem_inter.mpr ⟨(mem_inter.mp hv).2,d.g.jobGraph.in_block.mpr (hk v hv)⟩)

omit [Fintype V] [QCode V] in
theorem singles_sum (hd : d.Ok) (hs : d.Sound s) (A : Finset V) :
    (∑ v ∈ A \ s.1.2, s.2.2 v) ≤ Units.mass d.p (d.fresh s) := by
  have he : (∑ v ∈ A \ s.1.2, s.2.2 v) = ∑ v ∈ (A \ s.1.2) ∩ d.points, d.p v := by
    rw [sum_congr rfl (fun v hv => hs.old v (mem_sdiff.mp hv).2)]
    exact (sum_subset inter_subset_left (fun v hv hn => hd.gone v fun hx =>
      hn (mem_inter.mpr ⟨hv,hx⟩))).symm
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hv =>
    mem_sdiff.mpr ⟨(mem_inter.mp hv).2,(mem_sdiff.mp (mem_inter.mp hv).1).2⟩)
    (fun _ _ _ => hd.nn _)

theorem end_bill (hd : d.Ok) (hs : d.Sound s) :
    d.g.bill s.1.1 + d.g.rent s.1.1 s.2.2 ≤
    d.book Cfg.N s + Units.mass d.p (d.fresh s) := by
  obtain ⟨A,ha,he⟩ := d.g.rent_selected s.1.1 hs.nn
  have hb := covered_sum hs ha
  have hc := singles_sum hd hs A
  have hsplit := sum_inter_add_sum_sdiff A s.1.2 s.2.2
  rw [book,scale,Nat.sub_self,Clock.z_start,he]
  linarith only [hb,hc,hsplit]

end Domain

end
end R65.Stop
