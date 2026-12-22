import RP.SF167.Coefficient

namespace R67
open Finset

/-- The only data-dependent numbers needed for any node of the final matrix. -/
structure NodeGrid {V E D : Type} [Fintype V] [Fintype D] [Fintype E]
    [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D]
    (g : Net V E D) (es : List E) (a : Front E D) (d : ℕ) (B : ℚ) (P : Finset E) : Prop where
  limit : 1 ≤ B
  cost : ∀ e, Narrow d B (g.cost e)
  bill : ∀ F, Narrow d B (g.bill F)
  volume : Narrow d B (g.ordinaryY es P)
  exposure : ∀ σ, Narrow d B (refundCap*LP.y g es P σ)
  sales : ∀ σ, Narrow d B ((a P).v σ)
  cash : Narrow d B (Matrix.received g a P)

namespace Orders
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [DecidableEq D] [QCode V] [QCode E] [QCode D] (g : Net V E D)
    {d : ℕ} {P : Finset E} {es : List E}

omit [Fintype D] [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem span_le (hg : g.possible) (hall : ∀ i, i ∈ es) (P : Finset E) :
    g.ordinaryY es P ≤ g.bill univ :=
  (g.y_lower hg es hall P).trans (g.opt_le (g.lift_serves hg subset_union_right))


theorem revenue_le (hg : g.possible) (hall : ∀ i,i ∈ es) (P : Finset E) :
    0 ≤ Matrix.received g (row g es) P ∧ Matrix.received g (row g es) P ≤ refundCap*g.bill univ := by
  have ht := (valid hg hall).pricing P
  have hn : 0 ≤ (row g es P).C g :=
    sum_nonneg fun _ _ => mul_nonneg ((row g es P).nn _) (g.bill_nn _)
  have hc : p*(quoteCap*massCap)≤refundCap := by norm_num [p,quoteCap,massCap,refundCap]
  refine ⟨mul_nonneg p_pos.le hn,(mul_le_mul_of_nonneg_left ht.settled p_pos.le).trans ?_⟩
  rw [←mul_assoc]
  exact mul_le_mul hc (span_le g hg hall P) (g.y_nonneg hg es hall P) ref_pos.le

omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem local_input (d : ℕ) (es : List E) (P : Finset E) : d ∣ localGrid g es d P :=
  ((Nat.dvd_mul_right d _).trans (Nat.dvd_mul_right _ _)).trans (Nat.dvd_mul_right ..)

omit [Fintype D] [Fintype V] [DecidableEq V] [DecidableEq D] [DecidableEq E]
    [QCode V] [QCode E] [QCode D] in
theorem input_narrow (hw : ∀ i, OnGrid d (g.cost i)) {k : ℕ} (hk : d ∣ k) :
    (∀ e, Narrow k (1+g.bill univ) (g.cost e)) ∧
    (∀ F, Narrow k (1+g.bill univ) (g.bill F)) := by
  have hb : g.bill univ ≤ 1+g.bill univ := le_add_of_nonneg_left zero_le_one
  have he (i) := (hw i).lift hk
  refine ⟨fun e => Narrow.from_nn (he e) (g.nn _) ?_,?_⟩
  · exact (single_le_sum (f:=g.cost) (fun i _ => g.nn i) (mem_univ _)).trans hb
  exact fun F => Narrow.from_nn (OnGrid.sum F (fun i _ => he i)) (g.bill_nn _)
    ((g.bill_mono (subset_univ _)).trans hb)

theorem data (hg : g.possible) (hall : ∀ i, i ∈ es) (hw : ∀ i, OnGrid d (g.cost i)) (P : Finset E) :
    NodeGrid g es (row g es) (localGrid g es d P) (refundCap*(1+g.bill univ)) P := by
  have hb : g.bill univ ≤ 1+g.bill univ := le_add_of_nonneg_left zero_le_one
  have h1 : 1 ≤ 1+g.bill univ := le_add_of_nonneg_right (g.bill_nn _)
  have hc := input_narrow g hw (local_input g d es P)
  have h2 : TickGrid (baseDen d E) (g.ordinary es P) := g.grid_growth es P _ hw
  have hu := le_mul_of_one_le_left (zero_le_one.trans h1) (show 1≤refundCap by norm_num [refundCap])
  refine ⟨h1.trans hu,fun e => (hc.1 e).increase hu,fun U => (hc.2 U).increase hu,?_,?_,?_,?_⟩
  · exact Narrow.from_nn (g.grid_volume h2 P).to_pool (g.y_nonneg hg es hall _)
      ((span_le g hg hall _).trans (hb.trans hu))
  · intro σ
    let _ : DecidableEq D := fun _ _ => Classical.propDecidable _
    have he : g.publicTime P (g.ordinary es P) σ ≤ g.ordinaryY es P :=
      (single_le_sum (f:=g.publicTime P (g.ordinary es P))
        (fun _ _ => g.public_nn _ _ _) (mem_univ _)).trans_eq (g.sum_public (g.ordinary_spec hg es hall P))
    have hx : OnGrid (localGrid g es d P) (LP.y g es P σ) := (g.grid_time_of h2 P σ).to_pool
    have hz : OnGrid (localGrid g es d P) (refundCap*LP.y g es P σ) := by
      simpa only [refundCap,Nat.cast_ofNat] using hx.nat_mul 2000000000002
    exact Narrow.from_nn hz (mul_nonneg ref_pos.le (g.public_nn _ _ _))
      (mul_le_mul_of_nonneg_left (he.trans ((span_le g hg hall _).trans hb)) ref_pos.le)
  · intro σ
    exact Narrow.from_nn (OnGrid.of_unit (load_grid g P σ))
      (Bid.fraction_nn _ (row g es P).nn _) (((valid hg hall).pricing P).total σ |>.trans ((show massCap≤refundCap by
        norm_num [massCap,refundCap]).trans (le_mul_of_one_le_right ref_pos.le h1)))
  · have hr := revenue_le g hg hall P
    exact Narrow.from_nn (receipt_grid g P es hw) hr.1 (hr.2.trans (mul_le_mul_of_nonneg_left hb ref_pos.le))

end Orders
end R67
