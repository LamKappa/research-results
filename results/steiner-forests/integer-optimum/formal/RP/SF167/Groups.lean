import RP.SF167.CompareGroups
/-! True groups retain all previous members. Z includes the original paid
prefix, the comparison's real edges and all previously taken trial links.
Y is the integral of twice the number of groups with live leaders. -/
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}
variable {Z L K' U' : Finset (TrialID V E)} {i' : TrialID V E}
variable {Y : ℚ}


inductive Groups : Finset E → History E → Finset V → (V → ℚ) →
    Finset (TrialID V E) → Finset (TrialID V E) → ℚ → Prop
  | done {P : Finset E} {Z : Finset (TrialID V E)} (complete : g.serves P)
      (satisfies : g.overlay.serves Z) :
      Groups P .done ∅ (fun _ => 0) Z ∅ 0
  | step {P : Finset E} {i : E} {t : ℚ} {h : History E} {S B : Finset V}
      {p : V → ℚ} {Z L K : Finset (TrialID V E)} {Y : ℚ}
      (time : 0 ≤ t) (now : g.Leaders P S) (sub : B ⊆ S)
      (complete : g.overlay.serves Z) (guard : g.protects P Z)
      (uses : L ⊆ g.links P (insert i P) S)
      (rank : ∀ W, S ⊆ W → L.card + g.overlay.spread (Z ∪ L) W ≤ g.overlay.spread Z W)
      (tail : Groups (insert i P) h B p (Z ∪ L) K Y) :
      Groups P (.tick i t h) S (payNow t S p) Z (L ∪ K)
        (2*t*(g.overlay.spread Z S:ℚ)+Y)

theorem get_groups (hr : g.Roster P h S p) (hz : g.overlay.serves Z)
    (hp : g.protects P Z) : ∃ K Y, g.Groups P h S p Z K Y := by
  induction hr generalizing Z with
  | done hh => exact ⟨_,_,.done hh hz⟩
  | @tick P i t h S B p ht ha hs _ ih =>
    have h1 (j) (hj : j ∈ g.links P (insert i P) S) :
        (g.overlay.ends j).1 ∈ S ∧ (g.overlay.ends j).2 ∈ S :=
      ⟨(mem_filter.mp hj).2.2.1,(mem_filter.mp hj).2.2.2.1⟩
    obtain ⟨L,hL,hw,hc⟩ := g.overlay.supplement Z h1
    have hn := g.protect_next ha (subset_insert i P) hp hw
    obtain ⟨K,Y,hh⟩ := ih (g.overlay.lift_serves hz subset_union_left) hn
    exact ⟨_,_,.step ht ha hs hz hp hL hc hh⟩

theorem group_roster (h1 : g.Groups P h S p Z K' Y) : g.Roster P h S p := by
  induction h1 with
  | done h _ => exact .done h
  | step ht h1 h2 _ _ _ _ _ ih => exact .tick ht h1 h2 ih

theorem group_volume (h1 : g.Groups P h S p Z K' Y) : Y ≤ g.volume h P := by
  induction h1 with
  | done => exact le_rfl
  | @step P i t h S B p Z L K Y ht h1 _ hz hp _ _ _ ih =>
    have hc : 2*(g.overlay.spread Z S:ℚ) ≤ (g.active P).card := by
      exact_mod_cast g.few_groups h1 hp hz
    rw [volume]
    linarith only [ih,mul_le_mul_of_nonneg_left hc ht]

theorem group_rank (h1 : g.Groups P h S p Z K' Y) (hs : S ⊆ U) :
    K'.card + g.overlay.spread (Z ∪ K') U = g.overlay.spread Z U := by
  apply le_antisymm
  · induction h1 with
    | done => simp
    | @step P i t h S B p Z L K Y _ _ hb _ _ _ hc _ ih =>
      have h' := ih (hb.trans hs)
      have h'' := hc U hs
      rw [← union_assoc]
      have := card_union_le L K
      omega
  · rw [Nat.add_comm]
    exact g.overlay.spread_union _ _ _

end
end R67.Net
