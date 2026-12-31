import RP.SF165.Supply.Pool
import RP.SF165.Ledger.Service

/-! Anchor revenue for the first two periods. A shifted row has a
public pivot in a timely owner. Competing claims are withdrawn at the
full price cap, including claims which would have been base rows. -/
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

section
omit [QCode V] [QCode E] [QCode D]

def shifted (c : Scene g P F h Y T) (s : Mask D → ℚ) :=
  (g.labels P h).filter fun i => switchable c i ∧ Cfg.R*Pricing.fraction g P h i<s i
def surplus (c : Scene g P F h Y T) (s : Mask D → ℚ) :=
  ∑ i ∈ g.labels P h,Ledger.reroute c s i*g.publicTime P h i
def combinedBase (c : Scene g P F h Y T) (s : Mask D → ℚ) (Q : Partition V) :=
  incomeKnown c Q s+surplus c s

omit [DecidableEq D] in
theorem surplus_eq (c : Scene g P F h Y T) (s : Mask D → ℚ) :
    surplus c s =
      ∑ i ∈ shifted c s,(reward g P h s i-Cfg.R*Pricing.fraction g P h i*g.publicTime P h i) := by
  rw [surplus,shifted,sum_filter]
  apply sum_congr rfl
  intro i _
  unfold Ledger.reroute reward
  by_cases he : switchable c i
  · simp only [he,true_and,ite_true]
    split
    next hh => rw [max_eq_right (sub_nonneg.mpr hh.le),sub_mul]
    next hh => rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hh)),zero_mul]
  simp [he]

def pivotName (N : Finset V → Finset D) (i : Mask D) (d : D) :=
  if h : ∃ d ∈ univ.biUnion N,i d≠0 then h.choose else d
def spared (c : Scene g P F h Y T) (N : Finset V → Finset D)
    (s : Mask D → ℚ) (Q : Partition V) (d : D) :=
  (withinOwners c Q).filter fun i => ∀ j ∈ shifted c s,i (pivotName N j d)=0
def swapped (c : Scene g P F h Y T) (N : Finset V → Finset D)
    (s : Mask D → ℚ) (Q : Partition V) (d : D) :=
  spared c N s Q d ∪ shifted c s
def lost (c : Scene g P F h Y T) (N : Finset V → Finset D)
    (Q : Partition V) (d : D) (i : Mask D) :=
  (withinOwners c Q).filter fun j => j (pivotName N i d)≠0

theorem has_pivot (hp : ∀ J,c.pivot J ⊆ N J) (hi : i ∈ shifted c s) (d : D) :
    pivotName N i d ∈ univ.biUnion N ∧ i (pivotName N i d) ≠ 0 := by
  obtain ⟨J,hJ,hk⟩ := (mem_filter.mp hi).2.1.2.2
  obtain ⟨x,hx,hv⟩ := (c.basis J).witness hJ hk
  have ht : ∃ x ∈ univ.biUnion N,i x≠0 :=
    ⟨x,mem_biUnion.mpr ⟨_,mem_univ _,hp _ hx⟩,hv⟩
  rw [pivotName,dite_eq_left ht]
  exact ht.choose_spec

theorem apart (c : Scene g P F h Y T) (N : Finset V → Finset D)
    (s : Mask D → ℚ) (Q : Partition V) (d : D) :
    Disjoint (spared c N s Q d) (shifted c s) := by
  apply disjoint_left.mpr
  exact fun i hi hj => (mem_filter.mp hj).2.1.1 (mem_filter.mp (mem_filter.mp hi).1).2.1

theorem different (hp : ∀ J,c.pivot J ⊆ N J)
    (hi : i ∈ shifted c s) (hj : j ∈ shifted c s) (hne : i≠j) (d : D) :
    i (pivotName N j d)=0 := by
  obtain ⟨h₁,⟨_,ha,_⟩,_⟩ := mem_filter.mp hi
  obtain ⟨h₂,⟨_,hb,_⟩,_⟩ := mem_filter.mp hj
  by_contra hn
  exact hne (R67.Net.exclusive c.history h₁ h₂ ((Pricing.preferred c.history h₁).mp ha)
    ((Pricing.preferred c.history h₂).mp hb) hn (has_pivot hp hj d).2)

theorem valid_book : swapped c N s Q d ⊆ g.labels P h :=
  union_subset ((filter_subset ..).trans (filter_subset ..)) (filter_subset ..)

theorem Limit.swapped (hL : Limit g P h N b₀ W) (hp : ∀ J,c.pivot J ⊆ N J)
    (hg : Grouped V (Grades.groups Grades.seats) Q)
    (s : Mask D → ℚ) (d : D) :
    (∑ i ∈ Period.swapped c N s Q d,b₀ i) ≤ ∑ J,W J := by
  let M (S) := (spared c N s Q d).filter fun i => owners g P F i ⊆ S
  let Z (S : Finset (Finset V)) := (shifted c s).filter fun i => pivotName N i d ∈ S.biUnion N
  apply hL.grouped hg univ (fun S => M S ∪ Z S)
  · intro S _
    exact (union_subset_union (filter_subset ..) (filter_subset ..)).trans valid_book
  · intro S _
    rw [inter_univ]
    refine add_private (f:=fun i => pivotName N i d) (network c hp ?_) ?_
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact ⟨(mem_filter.mp (mem_filter.mp h₁).1).2.1,h₂⟩
    intro j hj
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    refine ⟨hz,(has_pivot hp hj d).2,?_,fun _ hh hn => different hp (mem_filter.mp hh).1 hj hn d⟩
    exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2 j hj
  intro i hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨S,hS,h₁⟩ := (mem_filter.mp (mem_filter.mp h).1).2.2
    exact mem_biUnion.mpr ⟨S,hS,mem_union_left _ (mem_filter.mpr ⟨h,h₁⟩)⟩
  obtain ⟨J,hJ,hd⟩ := mem_biUnion.mp (has_pivot hp h d).1
  obtain ⟨S,hS,hm⟩ := mem_biUnion.mp (show J ∈ Q.biUnion id by rw [hg.whole];exact hJ)
  exact mem_biUnion.mpr ⟨S,hS,mem_union_right _ (mem_filter.mpr
    ⟨h,mem_biUnion.mpr ⟨_,hm,hd⟩⟩)⟩

theorem displaced (hp : ∀ J,c.pivot J ⊆ N J) (hs : Stated g P h s)
    (Q : Partition V) (hi : i ∈ shifted c s) (d : D) :
    (∑ j ∈ lost c N Q d i,reward g P h s j)
      ≤ Cfg.R*Pricing.fraction g P h i*g.publicTime P h i := by
  have ht : lost c N Q d i ⊆
      (g.labels P h).filter fun j => i ≠ j ∧ j (pivotName N i d)≠0 := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    obtain ⟨h₃,h₄,_⟩ := mem_filter.mp h₁
    exact mem_filter.mpr ⟨h₃,fun he => (mem_filter.mp hi).2.1.1 (he.symm ▸ h₄),h₂⟩
  have hm := Pricing.other_mentions c.history (mem_filter.mp hi).1
    (mem_filter.mp hi).2.1.2.1 (has_pivot hp hi d).2
  have he := mul_le_mul_of_nonneg_left hm (show 0 ≤ Cfg.R by norm_num [Cfg.R])
  rw [←mul_assoc,mul_sum] at he
  apply le_trans _ he
  have hr : lost c N Q d i ⊆ g.labels P h := ht.trans (filter_subset ..)
  refine le_trans (sum_le_sum (s:=lost c N Q d i) fun j hj =>
    mul_le_mul_of_nonneg_right (hs _ (hr hj)).2 (g.public_nn P h j)) ?_
  exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ =>
    mul_nonneg (by norm_num [Cfg.R]) (g.public_nn ..))

theorem total_lost (hp : ∀ J,c.pivot J ⊆ N J) (hs : Stated g P h s)
    (Q : Partition V) (d : D) :
    (∑ i ∈ withinOwners c Q \ spared c N s Q d,reward g P h s i) ≤
      ∑ i ∈ shifted c s,Cfg.R*Pricing.fraction g P h i*g.publicTime P h i := by
  let f (j : Mask D) := if j ∈ g.labels P h then reward g P h s j else 0
  have hn : ∀ j,0≤f j := by
    intro j;unfold f
    split
    next hh => exact mul_nonneg (hs j hh).1 (g.public_nn ..)
    exact le_rfl
  have ht : withinOwners c Q \ spared c N s Q d ⊆ (shifted c s).biUnion (lost c N Q d) := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_sdiff.mp hj
    by_contra hu
    refine he (mem_filter.mpr ⟨hj,fun i hi => ?_⟩)
    by_contra hz
    exact hu (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,hz⟩⟩)
  have hv := (sum_le_sum_of_subset_of_nonneg (f:=f) ht (fun _ _ _ => hn _)).trans
    (bi_cost _ hn (lost c N Q d) (shifted c s))
  refine le_trans (le_of_eq ?_) (hv.trans (sum_le_sum fun i hi => le_trans
    (le_of_eq ?_) (displaced hp hs Q hi d)))
  · exact sum_congr rfl fun _ h => (ite_eq_left (mem_filter.mp (mem_sdiff.mp h).1).1).symm
  exact sum_congr rfl fun _ h => ite_eq_left (mem_filter.mp (mem_filter.mp h).1).1

theorem Limit.offer {x : ℚ} (hx : 0≤x)
    (hL : Limit g P h N (fun i => x*netPay g P h s τ i) W)
    (hp : ∀ J,c.pivot J ⊆ N J) (hs : Stated g P h s) (hτ : 0≤τ)
    (hg : Grouped V (Grades.groups Grades.seats) Q) (d : D) :
    x*combinedBase c s Q ≤ (∑ J,W J)+x*fee g P h τ := by
  have hh := hL.swapped hp hg s d
  rw [←mul_sum] at hh
  have hb : Period.swapped c N s Q d ⊆ g.labels P h := valid_book
  have hv := mul_le_mul_of_nonneg_left (restore (s:=s) hb hτ) hx
  rw [mul_add] at hv
  refine le_trans ?_ (hv.trans (add_le_add hh le_rfl))
  apply mul_le_mul_of_nonneg_left _ hx
  rw [combinedBase,surplus_eq,sum_sub_distrib,Period.swapped,sum_union (apart ..)]
  have he := sum_sdiff (f:=reward g P h s) (show spared c N s Q d ⊆ withinOwners c Q from filter_subset ..)
  change (∑ i ∈ withinOwners c Q,reward g P h s i)+_ ≤ _
  linarith only [he,total_lost hp hs Q d]

end
end
end R65.Supply.Period
