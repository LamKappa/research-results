import RP.SF167.AuctionBlock
import RP.SF165.Supply.Limits

/-! One cutoff shared across all owners. The individual minimizers in the
v3 construction are replaced by a single finite averaging step. -/
namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    {n b : ℕ} [prec : Era.Season.Precision]


theorem average_cut (hc : ActualClock g P F h Y T) (hf : g.Minimal P F)
    (hh : g.Progress P g.cost h) :
    ∃ m, Season.baseRank ≤ m ∧ m ≤ Season.threshold Season.rounds ∧
      endBill g P F T (fun _ => m) ≤ Season.tiny*g.bill F := by
  let w := fun k => endBill g P F T (fun _ => Season.threshold k)
  have hn : 0 < Season.rounds := Nat.mul_pos (by decide) Season.base_pos
  obtain ⟨k,hk,he⟩ := exists_min_image (Finset.range Season.rounds) w
    (nonempty_range_iff.mpr hn.ne')
  have hb : (∑ i ∈ Finset.range Season.rounds,w i) ≤ 2*g.bill F := by
    unfold w endBill
    rw [sum_comm]
    refine (sum_le_sum fun J _ => Season.charge_avg g P F T J Season.rounds).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (total_load hc hf hh) (by norm_num)
  have hs := (sum_le_sum he).trans hb
  rw [sum_const,nsmul_eq_mul,card_range] at hs
  have h₁ : (Season.rounds:ℚ) = 2*(Season.baseRank:ℚ) := by simp [Season.rounds]
  rw [h₁] at hs
  refine ⟨Season.threshold k,?_,Season.threshold_mono (mem_range.mp hk).le,?_⟩
  · exact (show Season.baseRank = Season.threshold 0 by simp [Season.threshold]).trans_le
      (Season.threshold_mono (Nat.zero_le _))
  · rw [Season.tiny,one_div,inv_mul_eq_div,le_div_iff₀ Season.positive_base]
    change w k * _ ≤ _
    linarith only [hs]

structure Shared (g : Net V E D) (P F : Finset E) (h : History E)
    (Y : ℚ) (T : Finset (Era V E)) where
  view : Season.Scene g P F h Y T
  cut : ℕ
  fixed : ∀ J, view.cap J = cut

theorem shared (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hr : g.Routing P F s) (hy : Y ≤ g.bill F) :
    ∃ a : Shared g P F h Y T, a.view.paths = s := by
  obtain ⟨m,h₁,h₂,h₃⟩ := average_cut hc hf hh
  obtain ⟨u,hu⟩ := Era.floor_exists hc
  obtain ⟨l,hl⟩ := Season.good_shift hc hf hh hy u
  choose d hd using (fun J => choose_pivot hc J (fun _ => m))
  exact ⟨⟨⟨hc,hh,hf,s,hr,fun _ => m,fun _ => h₁,fun _ => h₂,h₃,d,hd,u,hu,l,hl⟩,
    m,fun _ => rfl⟩,rfl⟩

namespace Shared
variable (a : Shared g P F h Y T)

theorem low : Season.baseRank ≤ a.cut := (a.view.low ∅).trans_eq (a.fixed _)
theorem high : a.cut ≤ Season.threshold Season.rounds := (a.fixed ∅).symm.trans_le (a.view.high _)
theorem pos : 0 < a.cut := Season.base_pos.trans_le a.low
theorem bound (ht : Season.baseRank = Supply.Grades.horizonAt (Supply.Grades.indexAt n))
    (hn : n < Supply.Grades.visits) : a.cut ≤ Supply.Grades.mStar := by
  apply a.high.trans
  unfold Season.threshold Season.rounds
  rw [ht]
  exact Supply.Grades.maximum_bound Supply.Grades.cutoffAt hn

end Shared
end
end R65.Ledger
