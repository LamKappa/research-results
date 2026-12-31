import RP.SF165.Supply.Roster
import RP.SF165.Ledger.MissedPositions
/- C21 adaptation from v3 Laying.lean 408201c61cb753c6c51ce669b047b4e9d513436eb29187cd2d916bc3cd2d2311. -/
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

omit tune in
theorem cutoff_antitone : Antitone (fun j => Tickets.frac (indexAt j)) := by
  intro i j h
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (next_positive i))
    (Nat.cast_le.mpr (ascending.monotone h))
def slice (g : Net V E D) (P : Finset E) (h : History E) (j : ℕ) :=
  ∑ i ∈ g.labels P h,layer g P h j i

omit [DecidableEq D] [Fintype E] in
omit tune in
theorem slices_disjoint (hh : g.Progress P g.cost h) :
    ∑ j ∈ range visits,slice g P h j ≤ g.volume h P := by
  let L (j : ℕ) := (g.labels P h).filter fun i =>
    Tickets.frac (indexAt (j+1)) ≤ g.x P h i ∧ g.x P h i < Tickets.frac (indexAt j)
  have dis (j k : ℕ) (hjk : j<k) : Disjoint (L j) (L k) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,h1,_⟩ := mem_filter.mp hi
    have h2 := (mem_filter.mp hj).2.2
    exact h2.not_ge ((cutoff_antitone (Nat.succ_le_of_lt hjk)).trans h1)
  have hd : (↑(range visits) : Set ℕ).PairwiseDisjoint L := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with he|he
    · exact dis _ _ he
    exact (dis _ _ he).symm
  have hs : (range visits).biUnion L ⊆ g.labels P h := biUnion_subset.mpr fun _ _ => filter_subset ..
  have ht := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => g.public_nn P h i)
  rw [sum_biUnion hd,Net.labels_sum hh] at ht
  simpa only [slice,layer,← sum_filter] using ht

variable [QCode D] {j₀ : ℕ} {z : Page (Mask D) D}
def miss (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ) (z : Page (Mask D) D) (i : Mask D) :=
  if i ∈ Badge.displayed g P h n then
    Tickets.skipped (Badge.displayed g P h n) (sourceRights g P h) z i else 0

def deficit (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ) (z : Page (Mask D) D) :=
  ∑ i ∈ g.labels P h,g.publicTime P h i*miss g P h n z i

omit tune [Fintype E] [QCode D] in
theorem miss_nn (g : Net V E D) (P : Finset E) (h : History E) (n : ℕ)
    (z : Page (Mask D) D) (i : Mask D) : 0 ≤ miss g P h n z i := by
  unfold miss Tickets.skipped
  split_ifs <;> norm_num

omit tune [Fintype E] in
theorem miss_chance (hh : g.Progress P g.cost h) {n : ℕ} (hn : 0<n) (i : Mask D) :
    average (sheets g P h n) (fun z => miss g P h n z i) ≤ ε := by
  rw [average_on,sheets_eq]
  obtain ⟨h0,_,hx,_⟩ := Badge.submitted hh (d:=visits) Supply.Grades.positive hn
  rw [div_le_iff₀ (Nat.cast_pos.mpr h0)]
  by_cases hi : i ∈ Badge.displayed g P h n
  · simp only [miss,ite_eq_left hi]
    have he : (1:ℚ)/(visits:ℚ)=ε := by norm_num [visits,ε]
    rw [←he,one_div,inv_mul_eq_div]
    exact hx i hi
  simp only [miss,ite_eq_right hi,List.map_const',List.sum_replicate,nsmul_zero]
  exact mul_nonneg Cfg.ε_pos.le (Nat.cast_nonneg _)

omit tune [Fintype E] in
theorem deficit_bound (hh : g.Progress P g.cost h) {n : ℕ} (hn : 0<n) :
    average (sheets g P h n) (deficit g P h n) ≤ ε*g.volume h P := by
  unfold deficit
  rw [← average_bill _ _ _ (miss g P h n),← Net.labels_sum hh,mul_comm,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (miss_chance hh hn i) (g.public_nn ..)
end
end R65.Ledger.Coverage
