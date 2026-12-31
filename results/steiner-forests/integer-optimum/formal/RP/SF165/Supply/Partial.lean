import RP.SF165.Supply.Pool
import RP.SF165.Ledger.Service

/-! The base owners retire at individual times, so a known row lasts
until the largest exposure among its actual owners. The group
comparison applies at every threshold including empty subgroups. -/
namespace R65.Supply.Period
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene (Partition together)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)
open R65.Supply.Pins (Ordinary Credit Denied span fullDues capital purse gross)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j : Mask D} {I B S : Finset (Mask D)}
    {s : Mask D → ℚ} {τ v : ℚ} {b : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {N : Finset V → Finset D} {Q : Partition V}
    {z : Mask D → Rate.Action} {O : Finset (Finset V)}

open R67.Era.Season.Scene.Brief (withinOwners switchable add_private incomeKnown)
open R67.Era.Season.Scene (bi_cost)
open R67.Era.Docket (Grouped)
variable {X : Finset (Finset V)} {b₀ : Mask D → ℚ} {W κ : Finset V → ℚ}

open Pins (firstDue singlesDue raised doubleDue)
variable {e : Finset V → ℚ}

def strongest (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) :=
  singlesDue c J R+max (raised c J R s b) (doubleDue c J R)

def survive (g : Net V E D) (P F : Finset E) (e : Finset V → ℚ) (i : Mask D) :=
  Cfg.o-Ledger.largest g P F e i

section
omit [QCode V] [QCode E] [QCode D]

omit [DecidableEq D] prec₀ in
theorem peak_at (e : Finset V → ℚ) (hi : J ∈ owners g P F i) :
    e J ≤ Ledger.largest g P F e i := le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hi))

omit [DecidableEq D] prec₀ in
theorem survive_ok (he : ∀ J,e J ≤ Cfg.o) (g : Net V E D) (P F : Finset E) (i : Mask D) :
    0 ≤ survive g P F e i ∧ survive g P F e i≤1 := by
  constructor
  · apply sub_nonneg.mpr
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with h|h
    · exact h.trans_le (by norm_num [Cfg.o])
    obtain ⟨J,_,rfl⟩ := mem_image.mp h
    exact he _
  exact (sub_le_self _ (le_max' _ _ (mem_insert_self ..))).trans (by norm_num [Cfg.o])

theorem Limit.by_levels (hL : Limit g P h N (netPay g P h s τ) W)
    (hp : ∀ J,c.pivot J ⊆ N J) (hs : Stated g P h s) (hτ : 0≤τ)
    (hg : Grouped V (Grades.groups Grades.seats) Q)
    (w : Mask D → ℚ) (u : Finset V → ℚ)
    (hw : ∀ i ∈ withinOwners c Q,0 ≤ w i ∧ w i ≤ 1)
    (hu : ∀ J,0 ≤ u J)
    (hv : ∀ i ∈ withinOwners c Q,∀ J ∈ owners g P F i,w i ≤ u J) :
    (∑ i ∈ withinOwners c Q,w i*reward g P h s i) ≤
      (∑ J,u J*W J)+fee g P h τ := by
  have ht := level_majorization (withinOwners c Q) univ w (netPay g P h s τ) u W
    (fun _ hi => (hw _ hi).1) (fun _ _ => hu _) (by
      intro t
      apply hL.known hp hg _ (filter_subset ..)
      intro i hi J hj
      obtain ⟨hi,hz⟩ := mem_above.mp hi
      exact mem_above.mpr ⟨mem_univ J,hz.trans (hv _ hi _ hj)⟩)
  have he := restore (s:=s) (show withinOwners c Q ⊆ g.labels P h from filter_subset ..) hτ
  have h₁ : (∑ i ∈ withinOwners c Q,(w i*reward g P h s i-w i*netPay g P h s τ i)) ≤
      ∑ i ∈ withinOwners c Q,(reward g P h s i-netPay g P h s τ i) := by
    refine sum_le_sum fun i hi => ?_
    rw [←mul_sub]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (net_le hs hτ (mem_filter.mp hi).1)) (hw _ hi).2
  rw [sum_sub_distrib,sum_sub_distrib] at h₁
  linarith only [ht,he,h₁]

end

variable [Fintype E] [Nonempty V]
theorem choice (u : Ordinary c s b N) (hτ : 0 ≤ τ) (hd : Denied g P h s τ b .preferred)
    (go : Finset V → Bool) :
    Limit g P h N (netPay g P h s τ)
      (fun J => purse c J τ-firstDue c J (N J) s b (go J)) := by
  have hv := Limit.make (N:=N) (s:=s) (c:=c) hτ (x:=1) zero_le_one
    (κ:=fun J => firstDue c J (N J) s b (go J)) (by
      intro O hO B hB hm
      simpa only [one_mul] using u.preferred hτ hd hO hB hm go)
  simpa only [one_mul] using hv

theorem partial_period (u : Ordinary c s b N) (hτ : 0 ≤ τ)
    (hd : Denied g P h s τ b .preferred)
    (hp : ∀ J,c.pivot J ⊆ N J)
    (hg : Grouped V (Grades.groups Grades.seats) c.baseGroups)
    (he : ∀ J,e J ≤ Cfg.o) :
    (∑ i ∈ withinOwners c c.baseGroups,survive g P F e i*reward g P h s i) ≤
      (∑ J,(Cfg.o-e J)*(purse c J τ-strongest c J (N J) s b))+fee g P h τ := by
  let go (J) := decide (doubleDue c J (N J) ≤ raised c J (N J) s b)
  have h₀ (J) : firstDue c J (N J) s b (go J)=strongest c J (N J) s b := by
    unfold firstDue strongest go
    split
    next h => rw [max_eq_left (of_decide_eq_true h)]
    next h => rw [max_eq_right (le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h)))]
  have h₁ := (choice u hτ hd go).by_levels hp u.books.market hτ hg
    (survive g P F e) (fun J => Cfg.o-e J)
    (fun i _ => survive_ok he _ _ _ i) (fun J => sub_nonneg.mpr (he J))
    (fun _ _ _ hj => sub_le_sub_left (peak_at _ hj) _)
  simpa only [h₀] using h₁

end
end R65.Supply.Period
