import RP.SF167.Trial
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}
variable {Z L K' U' : Finset (TrialID V E)} {i' : TrialID V E}


def waiting (P : Finset E) (Z : Finset (TrialID V E)) :=
  Z.filter fun a => a.isRight ∧ ¬g.walk P (g.overlay.ends a).1 (g.overlay.ends a).2

theorem old_spread (F : Finset E) (S : Finset V) :
    g.overlay.spread (realIds V F) S = g.spread F S := by
  have hb : g.overlay.block (realIds V F) = g.block F := by
    funext v
    ext x
    rw [in_block,in_block,real_walk]
  rw [spread,hb,spread]

omit [Fintype V] in
theorem paired_now (hp : P ⊆ Q) (hz : Z.toLeft ⊆ Q) (h : g.overlay.walk Z x y) :
    g.overlay.walk (realIds V Q ∪ g.waiting P Z) x y := by
  apply g.overlay.walk_iff_cut.mpr
  intro l hl
  obtain ⟨hre,hfake⟩ := g.overlay.closed_union.mp hl
  apply g.overlay.walk_const h
  intro i hi
  rcases i with e|⟨u,v⟩
  · exact hre (.inl e) (real_mem.mpr (hz (mem_toLeft.mpr hi)))
  · by_cases hw : g.walk P u v
    · exact g.overlay.walk_const (g.real_walk.mpr (g.lift_walk hw hp)) hre
    · exact hfake (.inr (u,v)) (mem_filter.mpr ⟨hi,rfl,hw⟩)

theorem awake_trial (ha : g.Leaders P S) (hp : P ⊆ Q) (hz : Z.toLeft ⊆ Q) :
    (g.awake P Q).card ≤ g.overlay.spread Z S + (g.waiting P Z).card := by
  rw [← g.leaders_cover ha hp]
  change g.spread Q S ≤ _
  rw [← g.old_spread]
  exact (g.overlay.spread_union _ _ _).trans
    (Nat.add_le_add_right (g.overlay.spread_anti (fun _ _ _ _ => g.paired_now hp hz)) _)

/-- Removing all paid-for virtual identifications in the final answer.
This holds even before filtering the virtual price menu by admissibility. -/
theorem replay_ledger (hr : g.Roster P h S p) (hp : P ⊆ Q) (hz : Z.toLeft ⊆ Q) :
    2*g.replayTime h P Q ≤ g.ghostBill h P Z + g.overlay.rent Z p := by
  induction hr generalizing Q with
  | @done P _ =>
    have hz : ∀ a ∈ Z, g.virtualFee .done P a = 0 := by
      intro a _
      rcases a with e|⟨x,y⟩ <;> simp [virtualFee,untilJoined]
    rw [replayTime,rent_zero,ghostBill,sum_eq_zero hz]; norm_num
  | @tick P i t h S B p ht ha hs tail ih =>
    have hh := ih (insert_subset_insert i hp) (hz.trans (subset_insert i Q))
    have h1 := g.awake_trial ha hp hz
    have hc : ((g.awake P Q).card:ℚ) ≤ g.overlay.spread Z S + ((g.waiting P Z).card:ℚ) :=
      by exact_mod_cast h1
    obtain ⟨hn,h0,_⟩ := g.prize_balance tail
    rw [replayTime,g.virtual_add,g.overlay.rent_pay ht hn
      (fun x hx => h0 _ (fun he => hx (hs he)))]
    unfold waiting at hc
    linarith only [hh,mul_le_mul_of_nonneg_left hc ht]

def delivery (h : History E) (P : Finset E) (Z : Finset (TrialID V E)) :=
  ship P Z ∪ g.replay h (P ∪ ship P Z)

theorem trial_delivery (hh : g.Progress P g.cost h) (hr : g.Roster P h S p)
    (Z : Finset (TrialID V E)) :
    g.completes P (g.delivery h P Z) ∧
    g.bill (g.delivery h P Z) ≤ g.realBill P Z + g.ghostBill h P Z + g.overlay.rent Z p := by
  obtain ⟨hm,hc⟩ := g.replay_result hh (subset_union_left (s₂:=ship P Z))
  have hs : Z.toLeft ⊆ P ∪ ship P Z := by
    intro e he
    by_cases h : e ∈ P
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  have hle := g.replay_ledger hr subset_union_left hs
  refine ⟨g.completes_add hm.serves,?_⟩
  rw [g.shipped,add_assoc]
  exact (g.union_le _ _).trans (add_le_add le_rfl (hc.trans hle))

end
end R67.Net
