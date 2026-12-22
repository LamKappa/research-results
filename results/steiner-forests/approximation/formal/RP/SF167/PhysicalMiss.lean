import RP.SF167.Laying
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Sweep
open Tickets (Page)
variable [QCode D] {j₀ : ℕ} {z : Page (Mask D) D}

omit [QCode D] in
theorem far_paid {v : ListOf D} (hi : i ∈ a.pureWords J)
    (hb : Law g P h v) (h₁ : i ∈ v.enabled)
    (he : i ∉ (filterBy g P h (limitAt n) v).enabled) :
    g.publicTime P h i ≤ a.taxes n i := by
  refine le_trans ?_ (taxes_here hi n)
  rw [localTax,le_div_iff₀ (Nat.cast_pos.mpr (reach_pos _))]
  apply le_trans _ (le_add_of_nonneg_right (age_nn ..))
  rw [mul_comm]
  apply le_of_not_gt
  intro h
  refine he (accepted.mpr ⟨h₁,?_⟩)
  intro x y
  exact (a.packet_owner hb h₁ (mem_filter.mp hi).2.2 x y).mono h.le

theorem missed_word (a : Scene g P F h Y T) (hj : j₀<visits) (d : D)
    (hz : z ∈ sheets g P h (indexAt j₀)) (hi : i ∈ g.labels P h) :
    let n := indexAt j₀
    let b := realList g P h j₀ d z
    (if a.basic i ∧ i ∉ b.enabled then g.publicTime P h i else 0) ≤
      a.taxes n i+layer g P h j₀ i+g.publicTime P h i*miss g P h n z i := by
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
    by_cases he : i ∈ (Parcel.display g P h n z d).enabled
    · exact (far_paid (n:=n) hJ (display_rules a.history hj hz d).1 he hp.2).trans
        ((le_add_of_nonneg_right h2).trans (le_add_of_nonneg_right h3))
    have hm : miss g P h n z i=1 := by
      rw [miss,ite_eq_left hh,Tickets.skipped]
      apply ite_eq_right
      intro hv
      apply he
      change i ∈ filterPairs (Badge.displayed g P h n) (Parcel.sourceRights g P h) z.kept
      rw [sparse_recheck]
      exact hv
    rw [hm,mul_one]
    exact le_add_of_nonneg_left (add_nonneg h1 h2)
  exact add_nonneg (add_nonneg h1 h2) h3

theorem loss_by_draw (a : Scene g P F h Y T) (hj : j₀<visits) (d : D)
    (hz : z ∈ sheets g P h (indexAt j₀)) (h₀ : threshold rounds ≤ seatsAt (indexAt j₀)) :
    a.lost (realList g P h j₀ d z) ≤
     ε*g.bill F+slice g P h j₀+deficit g P h (indexAt j₀) z := by
  have he := sum_le_sum (s:=g.labels P h) (fun i hi => missed_word a hj d hz hi)
  rw [sum_add_distrib,sum_add_distrib] at he
  exact he.trans (add_le_add (add_le_add (a.total_tax _ h₀) le_rfl) le_rfl)

omit [DecidableEq D] [QCode D] in
theorem vol_le (a : Scene g P F h Y T) :
    g.volume h P ≤ g.bill F :=
  (g.vol_cover a.history g.nn (g.covers_true a.minimal.serves)).trans_eq (g.value_true F)

theorem sweep_loss (a : Scene g P F h Y T) (hj : j₀<visits) (d : D)
    (h₀ : threshold rounds ≤ seatsAt (indexAt j₀)) :
    average (sheets g P h (indexAt j₀)) (fun z => a.lost (realList g P h j₀ d z)) ≤
     2*ε*g.bill F+slice g P h j₀ := by
  have hx := average_mono (l:=sheets g P h (indexAt j₀))
    (fun _ hz => a.loss_by_draw hj d hz h₀)
  rw [average_plus,average_flat (sheets_nonempty a.history j₀)] at hx
  refine hx.trans ?_
  have he := deficit_bound a.history (next_positive j₀)
  linarith only [he,mul_le_mul_of_nonneg_left a.vol_le eps_pos.le]
end Scene
end Season
end Era
end
end R67
