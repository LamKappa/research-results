import RP.SF165.Stop.Driver
import RP.SF165.Stop.Replay
import RP.SF165.Stop.Interface

/-! The stopping procedure before the final pruning. Only declared
trial connections can be taken for free inside an inquiry. The externally
returned IDs come from the original physical graph and its replay. -/

namespace R65.Stop
noncomputable section
open R67 R67.Net Finset
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P Q F : Finset E} {h : History E}
    {O S B : Finset V} {p q : V → ℚ} {rank : V → ℕ}
    {Z : Finset (TrialID V E)} {t : ℚ}
variable [Fintype E] [QCode V] [QCode E] {k : ℕ}

def points (p : V → ℚ) := univ.filter fun x => 0 < p x

def weighted (g : Net V E D) (P : Finset E) (h : History E) :
    Net V (TrialID V E) D :=
  {g.overlay with
    cost := fun e => g.physicalFee P e + max 0 (g.virtualFee h P e)
    nn := fun e => add_nonneg (g.physical_nn _ e) (le_max_left _ _)}

def problem (g : Net V E D) (P : Finset E) (h : History E) (p : V → ℚ)
    (rank : V → ℕ) : Domain V (TrialID V E) D :=
  ⟨weighted g P h,g.menu P h p,points p,p,rank⟩

omit [QCode V] [QCode E] in
theorem sound_input (r : g.Roster P h S p) (rank : V → ℕ) :
    (problem g P h p rank).Ok := by
  have hn := (g.prize_balance r).1
  exact ⟨hn,fun _ hx => (mem_filter.mp hx).2, fun v hv => le_antisymm
    (not_lt.mp fun he => hv (mem_filter.mpr ⟨mem_univ _,he⟩)) (hn v)⟩

omit [QCode V] [QCode E] [Fintype E] [Fintype V] in
theorem weighted_bill (r : g.Roster P h S p) (Z : Finset (TrialID V E)) :
    (weighted g P h).bill Z = g.realBill P Z + g.ghostBill h P Z := by
  simp only [weighted,bill,realBill,ghostBill,sum_add_distrib,
    max_eq_right (g.ghost_nn r _)]

omit [QCode V] [QCode E] [Fintype E] in
theorem total_points (r : g.Roster P h S p) : Units.mass p (points p) = 2*g.volume h P :=
  (sum_subset (subset_univ _) (fun v _ hv => le_antisymm (not_lt.mp (fun h =>
    hv (mem_filter.mpr ⟨mem_univ _,h⟩))) ((g.prize_balance r).1 v))).trans
      (g.prize_balance r).2.2

def cost (g : Net V E D) (P : Finset E) (h : History E)
    (Z : Finset (TrialID V E)) := g.bill (g.delivery h P Z)

def stop (g : Net V E D) (P : Finset E) (h : History E)
    (p : V → ℚ) (rank : V → ℕ) (k : ℕ) :=
  let d := problem g P h p rank
  g.delivery h P (d.best k (cost g P h) 0 Cfg.N d.start)

theorem feasible (hh : g.Progress P g.cost h) (hr : g.Roster P h S p) (rank : V → ℕ)
    (k : ℕ) :
    g.completes P (stop g P h p rank k) ∧ g.bill (stop g P h p rank k) ≤ 2*g.volume h P := by
  let d := problem g P h p rank
  refine ⟨(g.trial_delivery hh hr _).1,?_⟩
  have hx := d.base k (cost g P h) 0 Cfg.N d.start
  refine le_trans hx ?_
  change g.bill (g.delivery h P ∅) ≤ _
  have hh' := (g.trial_delivery hh hr ∅).2
  rw [realBill,ghostBill,sum_empty,sum_empty,zero_add,zero_add,
    g.overlay.rent_empty p (g.prize_balance hr).1,(g.prize_balance hr).2.2] at hh'
  exact hh'

omit [QCode V] [QCode E] in
theorem rests (hh : g.Progress P g.cost h) (hr : Priority g (points p) rank P h S p)
    (s : (problem g P h p rank).Trial) :
    cost g P h s.val.1.1 ≤ (weighted g P h).bill s.val.1.1 +
      (weighted g P h).rent s.val.1.1 s.val.2.2 := by
  rw [weighted_bill hr.roster]
  exact (deliver hh hr s.property.grant s.property.nn).2

theorem support {I : Type} {T : ℚ} {e : Exposure}
    (hh : g.Progress P g.cost h) (hr : Priority g (points p) rank P h S p)
    (hk : Band.Enough Band.shifts k)
    (hT : g.volume h P ≤ T)
    {q : R65.Stop.Table V (problem g P h p rank).Trial I}
    (ha : (problem g P h p rank).Compared (sound_input hr.roster rank) k hk T e q) :
    Clock.Evidence (2*g.volume h P) T (g.bill (stop g P h p rank k)) e := by
  rw [← total_points hr.roster]
  exact Domain.evidence ha (by
    change Units.mass p (points p) ≤ _
    rw [total_points hr.roster]
    exact mul_le_mul_of_nonneg_left hT (by norm_num)) _ (rests hh hr)

end
end R65.Stop
