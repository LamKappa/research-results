import RP.SF165.Supply.Roster
import RP.SF167.LetterCount
/- C21 adaptation from v3 MissedPositions.lean f5f7c868f89bebfdcb294e9acb99c521bf6e977aed764c7bae05655cfc77bb8d. -/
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



def lost (a : Scene g P F h Y T) (v : ListOf D) :=
  ∑ i ∈ g.labels P h, if a.basic i ∧ i ∉ v.enabled then g.publicTime P h i else 0

def localTax (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (n : ℕ) (J : Finset V) :=
  (g.bill (tree g P F J)+age g P F T J)/limitAt n

def taxes (a : Scene g P F h Y T) (n : ℕ) (i : Mask D) :=
  ∑ J, if i ∈ a.pureWords J then localTax g P F T n J else 0

omit tune [DecidableEq D] [Fintype E] in
theorem tax_nn (n : ℕ) (J : Finset V) : 0 ≤ localTax g P F T n J :=
  div_nonneg (add_nonneg (g.bill_nn _) (age_nn ..)) (Nat.cast_nonneg _)

omit [DecidableEq D] [Fintype E] in
theorem taxes_nn (a : Scene g P F h Y T) (n : ℕ) (i : Mask D) : 0 ≤ taxes a n i :=
  sum_nonneg fun J _ => by split;exact tax_nn ..;exact le_rfl

omit [DecidableEq D] [Fintype E] in
theorem taxes_here (hi : i ∈ a.pureWords J) (n : ℕ) : localTax g P F T n J ≤ taxes a n i :=
  (ite_eq_left hi).symm.le.trans (single_le_sum
    (f:=fun J => if i ∈ a.pureWords J then localTax g P F T n J else 0)
    (fun _ _ => by split; exact tax_nn ..; exact le_rfl) (mem_univ J))

omit tune [DecidableEq D] [Fintype E] in
theorem tax_scale (n : ℕ) (J : Finset V) :
    (2:ℚ)^(seatsAt n) * localTax g P F T n J =
       ε/8*(g.bill (tree g P F J)+age g P F T J) := by
  rw [localTax,limitAt,pow_add]
  push_cast
  have ht : (0:ℚ)<visits := Nat.cast_pos.mpr Supply.Grades.positive
  have hh : ε=(1:ℚ)/visits := (eq_div_iff ht.ne').mpr ((mul_comm ..).trans Supply.Grades.sweep_mass)
  rw [hh]
  field_simp

omit [DecidableEq D] [Fintype E] in
theorem total_tax (a : Scene g P F h Y T) (n : ℕ) (h₀ : Season.threshold Season.rounds ≤ seatsAt n) :
    (∑ i ∈ g.labels P h,taxes a n i) ≤ ε*g.bill F := by
  unfold taxes
  rw [sum_comm]
  have hq (J : Finset V) (_h : J ∈ univ) :
      (∑ i ∈ g.labels P h, if i ∈ a.pureWords J then localTax g P F T n J else 0) ≤
       ε/8*(g.bill (tree g P F J)+age g P F T J) := by
    rw [← tax_scale (n:=n),←sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (tax_nn ..)
    have hc : (g.labels P h).filter (fun i => i ∈ a.pureWords J) ⊆ a.pureWords J :=
      fun _ hi => (mem_filter.mp hi).2
    exact_mod_cast (card_le_card hc).trans ((a.word_limit J).trans
      (Nat.pow_le_pow_right (by decide : 0<2) h₀))
  apply (sum_le_sum hq).trans
  rw [←mul_sum,sum_add_distrib,exact_trees]
  have hx := total_ages a.clock a.minimal a.history
  linarith only [mul_le_mul_of_nonneg_left hx Cfg.ε_pos.le,mul_nonneg Cfg.ε_pos.le (g.bill_nn F)]

def layer (g : Net V E D) (P : Finset E) (h : History E) (j : ℕ) (i : Mask D) :=
  if Tickets.frac (indexAt (j+1)) ≤ g.x P h i ∧ g.x P h i < Tickets.frac (indexAt j)
    then g.publicTime P h i else 0
omit tune [DecidableEq D] [Fintype E] in
theorem layer_nn (g : Net V E D) (P : Finset E) (h : History E) (j : ℕ) (i : Mask D) :
    0 ≤ layer g P h j i := by unfold layer;split; exact g.public_nn ..; exact le_rfl

omit tune in
theorem next_positive (j : ℕ) : 0 < indexAt j := lt_of_lt_of_le (by decide : 0<2) (index_low j)
omit [DecidableEq D] [Fintype E] in
theorem left_bound {j : ℕ} (hs : g.x P h i < Tickets.frac (indexAt (j+1)))
    (hi : i ∈ a.pureWords J) :
    g.publicTime P h i ≤ taxes a (indexAt j) i := by
  obtain ⟨h₁,_,h₂⟩ := mem_filter.mp hi
  have hL := Net.endpoint_pos a.history h₁
  have hc : g.lastVisit P h i ≤ age g P F T J :=
    max_life a.history h₁ a.clock (fun _ hd => alone_at h₂ hd)
  have hg := next_positive (j+1)
  have hpos : 0 < (limitAt (indexAt j):ℚ) := Nat.cast_pos.mpr (reach_pos _)
  apply le_trans _ (taxes_here hi (indexAt j))
  unfold localTax
  rw [le_div_iff₀ hpos]
  have he : g.publicTime P h i*(indexAt (j+1):ℚ) ≤ g.lastVisit P h i := by
    rw [Net.x,Tickets.frac,div_lt_div_iff₀ hL (Nat.cast_pos.mpr hg),one_mul] at hs
    exact hs.le
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (step_up j).2) (g.public_nn ..)).trans
    (he.trans (hc.trans (le_add_of_nonneg_left (g.bill_nn _))))
end
end R65.Ledger.Coverage
