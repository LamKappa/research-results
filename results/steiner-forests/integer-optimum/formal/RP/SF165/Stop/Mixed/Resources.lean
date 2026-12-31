import RP.SF165.Stop.Mixed.Tax
import RP.SF165.Stop.Mixed.Anchored
import RP.SF165.Stop.Mixed.Raw

/-! Timely idle money and stranded one-crossing money have disjoint
sources. In particular a nontimely owner pays neither a signed
correction nor a last-name surcharge. -/

namespace R65.Stop.Mixed
noncomputable section
open Finset R67 R67.Era R67.Era.Season R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (mixed nc splitPart doublePart withinOwners waiting
  stranded realUse θ switchable)
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Crown V}
    {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
    {Q : Partition V}

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem idle_free (hm : mixed g P F (letter g o)) (hj : J ∈ unheld g P F h T o)
    (ht : timely g P F T a.cap J (letter g o)) :
    Cfg.d ≤ fund a z o J := by
  have hi := confirmed R hm (at_free.mp hj).1 ht
  simp only [stage,ite_eq_right (at_free.mp hj).2,offPlan] at hi
  exact (le_add_of_nonneg_right (ticket_nn R o J)).trans hi

theorem free_paid (ho : o ∈ book g T) (hm : mixed g P F (letter g o))
    (hj : J ∈ unheld g P F h T o) : tax a p o J ≤ fund a z o J := by
  by_cases ht : timely g P F T a.cap J (letter g o)
  · exact (free_tax hj).trans
      ((show Cfg.due ≤ Cfg.d by decide +kernel).trans (idle_free R hm hj ht))
  have hf : Brief.foreign a J (letter g o) := ⟨(at_free.mp hj).1,ht⟩
  rw [(late_zero (p:=p) (z:=z) hf ho).1]
  exact fund_nn R o J

theorem free_total (ho : o ∈ book g T) (hm : mixed g P F (letter g o)) :
    (∑ J ∈ unheld g P F h T o, tax a p o J) ≤
      ∑ J ∈ unheld g P F h T o, fund a z o J :=
  sum_le_sum fun _ hj => free_paid R ho hm hj

theorem funds_subset (ho : o ∈ book g T) (J₀ : Finset (Finset V))
    (hs : J₀ ⊆ owners g P F (letter g o)) :
    (∑ J ∈ J₀, fund a z o J) ≤ receipts a z o :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => fund_nn R o _)).trans (funds R ho)

theorem deposit_one (ho : o ∈ book g T) (hj : stranded a J o) :
    1-(z (letter g o)).hazard ≤ ∑ J, deposit a z o J := by
  have he := single_le_sum (f:=deposit a z o) (fun _ _ => deposit_nn R ho _) (mem_univ J)
  rw [deposit,waiting,ite_eq_left hj,mul_one] at he
  exact he

theorem deposit_low (ho : o ∈ book g T) (hj : stranded a J o) :
    1-Cfg.Q ≤ ∑ J, deposit a z o J :=
  (sub_le_sub le_rfl (R.terms.money _ (listed a.clock ho)).authorize.2.2.1).trans
    (deposit_one R ho hj)

theorem awaiting (ho : o ∈ book g T) (hm : mixed g P F (letter g o))
    (hc : nc g P F o = weight g F o) (hk : ¬a.known (letter g o)) :
    1-(z (letter g o)).hazard ≤ ∑ J, deposit a z o J := by
  obtain ⟨J,hj⟩ := (Brief.indistinct a ho hk).2.2
  exact deposit_one R ho ⟨hj,hm,Brief.many_owners a ho hm hj.1 hc⟩

theorem receipts_nn (ho : o ∈ book g T) : 0 ≤ receipts a z o :=
  (sum_nonneg fun _ _ => fund_nn R o _).trans (funds R ho)

theorem reserve_sum (ho : o ∈ book g T) :
    (∑ J ∈ kept g P F h T o,fund a z o J) +
    (∑ J ∈ unheld g P F h T o,fund a z o J) + (∑ J, deposit a z o J) ≤
    receipts a z o := by
  have he := collect R o
  rw [sum_cases (P:=P) (F:=F) (h:=h) ho] at he
  have hh : 0 ≤ ∑ J ∈ seniorAt g P F h T o,fund a z o J :=
    sum_nonneg fun _ _ => fund_nn R o _
  linarith only [he,hh]

theorem irregular (ho : o ∈ book g T) (hm : mixed g P F (letter g o))
    (hn : ¬a.normal o.1 o.2) :
    totalDue a p z o + (∑ J, deposit a z o J) ≤
      Cfg.doc + (∑ J ∈ kept g P F h T o, (adj a z J - fund a z o J)) +
        receipts a z o := by
  have hs : speaking g P F h T o ≤ Cfg.doc := by
    unfold speaking
    split
    · decide +kernel
    exact le_rfl
  rw [totalDue,cost,ite_eq_right hn,net_identity ho,sum_sub_distrib]
  linarith only [hs,tax_total (a:=a) (p:=p) ho,
    free_total R (p:=p) ho hm,reserve_sum R ho]

end
end R65.Stop.Mixed
