import RP.SF165.Supply.Roster
import RP.SF165.Ledger.Laying
/- C21 adaptation from v3 PhysicalMiss.lean 64b5ba2644fd2691618d8806be16cd33fd55f2f66721aae7ff4cd3e5684217be. -/
namespace R65.Ledger.Coverage
open R67 hiding ε
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

open R67.Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

open R67.Era.Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
open R67.Era.Season.Scene (alone_at within_owner)
open R67.Parcel (filterPairs prepaid Prices)
open R65.Supply (sourceRights sheets sheets_eq ListOf Law realList filterBy display_rules sparse_recheck sheets_nonempty)
open R65.Supply.Grades (arity visits seatsAt horizonAt indexAt index_low limitAt step_up reach_pos ascending arity_pos)
open R65.Cfg (ε)
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D}  {τ : ℚ}


open Tickets (Page)
variable [QCode D] {j₀ : ℕ} {z : Page (Mask D) D}

omit [QCode D] in
theorem far_paid {v : ListOf D} (hi : i ∈ a.pureWords J)
    (hb : Law g P h v) (h₁ : i ∈ v.enabled)
    (he : i ∉ (filterBy g P h (limitAt n) v).enabled) :
    g.publicTime P h i ≤ taxes a n i := by
  refine le_trans ?_ (taxes_here hi n)
  rw [localTax,le_div_iff₀ (Nat.cast_pos.mpr (reach_pos _))]
  apply le_trans _ (le_add_of_nonneg_right (age_nn ..))
  rw [mul_comm]
  apply le_of_not_gt
  intro hd₀
  refine he (Supply.accepted.mpr ⟨h₁,?_⟩)
  have hE (e : D) (he : e ∈ Supply.ports g P h v i) (t : Bool) :
      g.block (P ∪ F) (Supply.explicitEnd g e t)=J := by
    have h₀ : i e ≠ 0 := by
      rcases mem_union.mp he with he|he
      · obtain ⟨l,_,rfl⟩ := mem_image.mp he
        exact hb.marks _ h₁ _
      split at he
      · exact (mem_filter.mp he).2
      · contradiction
    obtain ⟨hu,hv⟩ := a.same_endpoint (mem_filter.mp hi).2.2 h₀
    unfold Supply.explicitEnd
    split <;> assumption
  intro d hd e he' x y
  exact (within_owner _ _ _ _ (hE d hd x) (hE e he' y)).mono hd₀.le

theorem missed_word (a : Scene g P F h Y T) (hj : j₀<visits) (d : D)
    (hz : z ∈ sheets g P h (indexAt j₀)) (hi : i ∈ g.labels P h) :
    let n := indexAt j₀
    let b := realList g P h j₀ d z
    (if a.basic i ∧ i ∉ b.enabled then g.publicTime P h i else 0) ≤
      taxes a n i+layer g P h j₀ i+g.publicTime P h i*miss g P h n z i := by
  intro n b
  have h1 := taxes_nn a n i
  have h2 := layer_nn g P h j₀ i
  have h3 := mul_nonneg (g.public_nn P h i) (miss_nn g P h n z i)
  split
  next hp =>
    obtain ⟨J,hJ⟩ := a.forced hi hp.1
    by_cases hs : g.x P h i<Tickets.frac (indexAt (j₀+1))
    · exact (left_bound hs hJ).trans ((le_add_of_nonneg_right h2).trans
        (le_add_of_nonneg_right h3))
    by_cases ht : g.x P h i<Tickets.frac n
    · have he : layer g P h j₀ i=g.publicTime P h i := ite_eq_left ⟨le_of_not_gt hs,ht⟩
      exact (he.ge.trans (le_add_of_nonneg_left h1)).trans (le_add_of_nonneg_right h3)
    have hh : i ∈ Badge.displayed g P h n := mem_filter.mpr ⟨hi,le_of_not_gt ht⟩
    by_cases he : i ∈ (Supply.display g P h n z d).enabled
    · exact (far_paid (n:=n) hJ (display_rules a.history hj hz d).1 he hp.2).trans
        ((le_add_of_nonneg_right h2).trans (le_add_of_nonneg_right h3))
    have hm : miss g P h n z i=1 := by
      rw [miss,ite_eq_left hh,Tickets.skipped]
      apply ite_eq_right
      intro hv
      apply he
      change i ∈ filterPairs (Badge.displayed g P h n) (Supply.sourceRights g P h) z.kept
      rw [sparse_recheck]
      exact hv
    rw [hm,mul_one]
    exact le_add_of_nonneg_left (add_nonneg h1 h2)
  exact add_nonneg (add_nonneg h1 h2) h3

theorem loss_by_draw (a : Scene g P F h Y T) (hj : j₀<visits) (d : D)
    (hz : z ∈ sheets g P h (indexAt j₀)) (h₀ : Season.threshold Season.rounds ≤ seatsAt (indexAt j₀)) :
    lost a (realList g P h j₀ d z) ≤
     ε*g.bill F+slice g P h j₀+deficit g P h (indexAt j₀) z := by
  have he := sum_le_sum (s:=g.labels P h) (fun i hi => missed_word a hj d hz hi)
  rw [sum_add_distrib,sum_add_distrib] at he
  exact he.trans (add_le_add (add_le_add (total_tax a _ h₀) le_rfl) le_rfl)

omit [DecidableEq D] [QCode D] in
theorem vol_le (a : Scene g P F h Y T) :
    g.volume h P ≤ g.bill F :=
  (g.vol_cover a.history g.nn (g.covers_true a.minimal.serves)).trans_eq (g.value_true F)

theorem sweep_loss (a : Scene g P F h Y T) (hj : j₀<visits) (d : D)
    (h₀ : Season.threshold Season.rounds ≤ seatsAt (indexAt j₀)) :
    average (sheets g P h (indexAt j₀)) (fun z => lost a (realList g P h j₀ d z)) ≤
     2*ε*g.bill F+slice g P h j₀ := by
  have hx := average_mono (l:=sheets g P h (indexAt j₀))
    (fun _ hz => loss_by_draw a hj d hz h₀)
  rw [average_plus,average_flat (sheets_nonempty a.history j₀)] at hx
  refine hx.trans ?_
  have he := deficit_bound a.history (next_positive j₀)
  linarith only [he,mul_le_mul_of_nonneg_left (vol_le a) Cfg.ε_pos.le]
end
end R65.Ledger.Coverage
