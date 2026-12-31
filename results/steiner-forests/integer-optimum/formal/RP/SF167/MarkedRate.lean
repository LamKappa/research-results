import RP.SF167.BadgeRefund
namespace R67
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {i j : Mask D} {d : D} {t : ℕ}

namespace Net
variable {R : Type} {s : E → Mask D} {e : E} {Z : R → Stamp V} {l : Finset V → Mask D} {r : R}

omit [Fintype D] in
theorem exact_crossing (hf : g.Minimal P F) (hs : g.Routing P F s)
    (hj : g.closed P (Z r).cut) (hi : Set.InjOn (g.owner P F) (g.cutEdges F Z r))
    (he : e ∈ g.cutEdges F Z r) :
    g.isolate P F (g.owner P F e) (g.word Z r) = s e := by
  rw [word,← sum_crossed hs hj,Wide.whole,map_sum,sum_eq_single e]
  · rw [g.isolate_row hf hs (mem_filter.mp he).1,ite_eq_left rfl]
  · intro z hz hn
    rw [g.isolate_row hf hs (mem_filter.mp hz).1,ite_eq_right (fun h => hn (hi hz he h))]
  exact fun hn => (hn he).elim

theorem enlarged_full (hf : g.Minimal P F) (hs : g.Routing P F s)
    (hj : g.closed P (Z r).cut) (hi : Set.InjOn (g.owner P F) (g.cutEdges F Z r))
    (he : e ∈ g.cutEdges F Z r)
    (hx : i = g.word Z r) (hn : i ∈ g.labels P h)
    (hp : g.x P h i ≤ 1) (ho : i ∉ Badge.omitted g P h t)
    (hv : g.isolate P F (g.owner P F e) i ∈ Badge.displayed g P h t) :
    g.extraRate P F s Z l (Badge.wanted g P h t) r = 4 := by
  subst i
  have sub : Badge.part (g.isolate P F (g.owner P F e) (g.word Z r)) (g.word Z r) := by
    intro d hd hz
    apply hd
    simp [isolate,hz]
  have hb := Badge.discover hn hp ho hv sub
  rw [exact_crossing hf hs hj hi he] at hb
  exact ite_eq_left ⟨e,he,hb⟩

def comboRate (n : ℕ) := (77/100)*(1/(1+2*(n:ℚ)))+(23/100)*(1/3)

omit [DecidableEq V] in
theorem base_extra (f : Mask D → Finset (Mask D)) (l : Finset V → Mask D) (s : E → Mask D)
    (g : Net V E D) (r : R) :
    comboRate ((g.cutEdges F Z r \ g.chosenMark P F s l).card) ≤
      g.extraRate P F s Z l f r/4 := by
  have hh := Wide.rate_good (g.chosenMark P F s l) (g.cutEdges F Z) r
  have hm : Wide.bonus (g.worldFee P F s Z l r)/4 =
      comboRate ((g.cutEdges F Z r \ g.chosenMark P F s l).card) := by
    simp only [comboRate,Wide.bonus,worldFee,Wide.rate,Wide.factor]
    push_cast
    ring
  rw [← hm]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold extraRate fullRate
  split
  · exact (Wide.bonus_closed (mul_nonneg (by norm_num) hh.1.le)
      (mul_le_of_le_one_right (by norm_num) hh.2)).2
  exact le_rfl

end Net
end
end R67
