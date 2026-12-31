import RP.SF165.Stop.Allocation

/-! Two separate caps for the very same accepted material and the
very same new equivalences. No refund is taken at the old discount. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] {p q : V → ℚ} {x y : V}


namespace Domain
variable {d : Domain V E D} {s : State V E} {t : ℕ}
    {L : List (Contract V E)} {w : Contract V E}

theorem Works.high (hd : d.Ok) (hL : d.Works s t L) :
    d.high (d.applyBatch s L) ≤ (∑ v ∈ d.roots s \ seen L, d.p v) +
      Units.total (fun w : Contract V E => w.2.1) L := by
  have law := allocated (s:=s) (d:=d) (L:=L) (q:=d.p) (a:=d.p)
    (b:=fun w => w.2.1) hd.nn (fun _ _ => hd.nn _)
    (fun _ hw => (hL _ hw).nonneg.trans (hL _ hw).order)
    (fun v hv _ => (Lead.leader_ok d.g.jobGraph s.2.1 d.p hv).2.2 _ hv (walk_self ..))
    (fun v _ hw h => (d.anchor_le _ _).trans ((hL _ hw).cap _ h))
  exact (sum_congr rfl (fun _ hv => (original hd hv).symm)).trans_le law

theorem Works.low (hd : d.Ok) (hs : d.Sound s) (hL : d.Works s t L) :
    d.low (d.applyBatch s L) ≤ (∑ v ∈ d.roots s \ seen L, d.adjusted s v) +
      Units.total (fun w : Contract V E => w.2.2) L := by
  refine allocated (s:=s) (d:=d) (L:=L) (q:=d.updated s L) (a:=d.adjusted s)
    (b:=fun w => w.2.2) (kept hd hs hL).nn
    (fun _ _ => peak_nn ..) (fun _ hw => (hL _ hw).nonneg) ?_ ?_
  · intro v hv hn
    rw [updated,ite_eq_left hv,ite_eq_right hn]
    exact le_peak _ (mem_inter.mpr ⟨hv,d.g.jobGraph.in_block.mpr
      (Lead.leader_ok d.g.jobGraph _ d.p hv).2.1⟩)
  intro v w hw hm
  by_cases hv : v ∈ s.1.2
  · have ha : d.anchor s v ∈ s.1.2 := by
      rw [anchor,ite_eq_left hv]
      exact (Lead.leader_ok d.g.jobGraph _ d.p hv).1
    have hh : d.p (d.anchor s v) ≤ w.2.2 := by
      by_contra! hl
      have hn := ((hL _ hw).grant _ hm hl).2.1
      exact (mem_sdiff.mp hn).2 ha
    exact ((kept hd hs hL).cap v).trans ((d.anchor_le s v).trans hh)
  rw [updated,ite_eq_right hv]
  rw [anchor,ite_eq_right hv] at hm
  exact priced_by _ hw hm

omit [QCode V] [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem net_bill (d : Domain V E D) (w : Contract V E) :
    d.net.bill w.1.1 = d.g.bill w.1.1.toLeft := by
  unfold bill
  conv_lhs => rw [← toLeft_disjSum_toRight (u:=w.1.1),sum_disjSum]
  simp only [net,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero]

omit [QCode V] [Fintype V] [DecidableEq V] in
theorem load_cost (d : Domain V E D) (L : List (Contract V E)) :
    d.g.bill (load L) ≤ Units.total (fun w : Contract V E => d.net.bill w.1.1) L := by
  induction L with
  | nil => simp [load,Units.total]
  | cons w L ih =>
    rw [load,Units.covered_add,Units.charge_cons,net_bill]
    exact (d.g.union_le ..).trans (add_le_add le_rfl ih)

omit [DecidableEq E] in
theorem combined (d : Domain V E D) (s : State V E) (t : ℕ) (L : List (Contract V E)) :
    Units.total ((d.shop t s).ask d.net) L =
      Units.total (fun w : Contract V E => d.net.bill w.1.1) L +
      (1-scale (t+1))*Units.total (fun w : Contract V E => w.2.1) L +
      scale (t+1)*Units.total (fun w : Contract V E => w.2.2) L := by
  induction L with
  | nil => simp [Units.total]
  | cons w L ih =>
    simp only [Units.charge_cons,ih]
    rw [Shop.ask,Shop.fee]
    change (d.net.bill w.1.1 + ((1-scale (t+1))*w.2.1+scale (t+1)*w.2.2)) + _ = _
    ring

def residual (d : Domain V E D) (s : State V E) (t : ℕ) (L : List (Contract V E)) :=
  (1-scale (t+1))*(∑ v ∈ d.roots s \ seen L, d.p v) +
    scale (t+1)*(∑ v ∈ d.roots s \ seen L, d.adjusted s v)

theorem transition (hd : d.Ok) (hs : d.Sound s) (hL : d.Works s t L) :
    d.book (t+1) (d.applyBatch s L) ≤ d.g.bill s.1.1 + d.residual s t L +
      Units.total ((d.shop t s).ask d.net) L := by
  have hu := mul_le_mul_of_nonneg_left (hL.high hd)
    (sub_nonneg.mpr (show scale (t+1) ≤ 1 from Clock.z_le _))
  have hl := mul_le_mul_of_nonneg_left (hL.low hd hs)
    (show 0 ≤ scale (t+1) from (Clock.z_pos _).le)
  have hb := (d.g.union_le s.1.1 (load L)).trans (add_le_add le_rfl (d.load_cost L))
  rw [book,residual,combined]
  change d.g.bill (s.1.1 ∪ load L) + _ + _ ≤ _
  linarith only [hu,hl,hb]

end Domain

end
end R65.Stop
