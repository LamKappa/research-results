import RP.SF167.ShiftedRow
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable {Q : Partition V} {S O : Finset (Finset V)} {I L : Finset (Mask D)}


def displaced (Q : Partition V) (i : Mask D) :=
  (withinOwners a Q).filter fun j => j (B.shiftName R i) ≠ 0

theorem reward_nn (hi : i ∈ g.labels P h) : 0 ≤ B.reward i :=
  mul_nonneg (B.amount hi).1 (g.public_nn ..)

theorem displaced_price (Q : Partition V) (hi : i ∈ B.shiftable) :
    (∑ j ∈ B.displaced R Q i,B.reward j)
      ≤ Price.R*Pricing.fraction g P h i*g.publicTime P h i := by
  have ht : B.displaced R Q i ⊆
      (g.labels P h).filter fun j => i ≠ j ∧ j (B.shiftName R i) ≠ 0 := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    obtain ⟨h₃,h₄,_⟩ := mem_filter.mp h₁
    exact mem_filter.mpr ⟨h₃,fun he => (mem_filter.mp hi).2.1.1 (he.symm ▸ h₄),h₂⟩
  have hm := Pricing.other_mentions a.history (mem_filter.mp hi).1
    (mem_filter.mp hi).2.1.2.1 (B.access R hi).2
  have he := mul_le_mul_of_nonneg_left hm (show 0 ≤ Price.R by norm_num [Price.R,quoteCap])
  rw [←mul_assoc,mul_sum] at he
  apply le_trans _ he
  have hr : B.displaced R Q i ⊆ g.labels P h := ht.trans (filter_subset ..)
  refine le_trans (sum_le_sum (s:=B.displaced R Q i) fun j hj =>
    mul_le_mul_of_nonneg_right (B.amount (hr hj)).2 (g.public_nn P h j)) ?_
  exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ =>
    mul_nonneg (by norm_num [Price.R,quoteCap]) (g.public_nn ..))

theorem displaced_total (Q : Partition V) :
    (∑ i ∈ withinOwners a Q \ B.preserved R Q, B.reward i) ≤
      ∑ i ∈ B.shiftable, Price.R*Pricing.fraction g P h i*g.publicTime P h i := by
  let f (j : Mask D) := if j ∈ g.labels P h then B.reward j else 0
  have hn : ∀ j,0≤f j := by
    intro j;unfold f
    split
    next hh => exact B.reward_nn hh
    exact le_rfl
  have hs : withinOwners a Q \ B.preserved R Q ⊆ B.shiftable.biUnion (B.displaced R Q) := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_sdiff.mp hj
    by_contra hu
    refine he (mem_filter.mpr ⟨hj,fun i hi => ?_⟩)
    by_contra hz
    exact hu (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,hz⟩⟩)
  have hv := (sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun _ _ _ => hn _)).trans
    (bi_cost _ hn (B.displaced R Q) B.shiftable)
  refine le_trans (le_of_eq ?_) (hv.trans (sum_le_sum fun i hi => le_trans
    (le_of_eq ?_) (B.displaced_price R Q hi)))
  · exact sum_congr rfl fun _ h => (ite_eq_left (mem_filter.mp (mem_sdiff.mp h).1).1).symm
  exact sum_congr rfl fun _ h => ite_eq_left (mem_filter.mp (mem_filter.mp h).1).1

def incomeKnown (a : Scene g P F h Y T) (Q : Partition V) (s : Mask D → ℚ) :=
  ∑ i ∈ withinOwners a Q,s i*g.publicTime P h i

theorem full_bound [Nonempty V] (hg : Docket.Grouped V cfg.b Q)
    (primary : Bool) (run : Finset V → Bool) :
    incomeKnown a Q B.s+B.surplus ≤ (∑ J,B.offer R primary run J)+2*ε*g.bill F := by
  have hh := (B.rescale_cost (B.live_book R Q)).trans
    (add_le_add (B.all_full R hg primary run) le_rfl)
  rw [fullBook,sum_union (B.separate R Q)] at hh
  rw [B.gain_eq,sum_sub_distrib]
  have he := sum_sdiff (f:=B.reward) (show B.preserved R Q ⊆ withinOwners a Q from filter_subset ..)
  change (∑ i ∈ withinOwners a Q,B.reward i)+_ ≤ _
  linarith only [he,hh,B.displaced_total R Q]

theorem layers [Nonempty V] (hg : Docket.Grouped V cfg.b Q)
    (primary : Bool) (run : Finset V → Bool) (w : Mask D → ℚ) (u : Finset V → ℚ)
    (hw : ∀ i ∈ withinOwners a Q,0 ≤ w i ∧ w i ≤ 1)
    (hu : ∀ J,0 ≤ u J)
    (hs : ∀ i ∈ withinOwners a Q,∀ J ∈ owners g P F i,w i ≤ u J) :
    (∑ i ∈ withinOwners a Q,w i*B.reward i) ≤
       (∑ J,u J*B.offer R primary run J)+2*ε*g.bill F := by
  have ht := level_majorization (withinOwners a Q) univ w B.available u
    (B.offer R primary run) (fun _ hi => (hw _ hi).1) (fun _ _ => hu _) (by
      intro z
      apply B.base_subset R hg primary run _ (filter_subset ..)
      intro i hi J hj
      obtain ⟨hi,hz⟩ := mem_above.mp hi
      exact mem_above.mpr ⟨mem_univ J,hz.trans (hs _ hi _ hj)⟩)
  have he := B.rescale_cost (show withinOwners a Q ⊆ g.labels P h from filter_subset ..)
  have h₁ : (∑ i ∈ withinOwners a Q, (w i*B.reward i-w i*B.available i)) ≤
      ∑ i ∈ withinOwners a Q,(B.reward i-B.available i) := by
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    apply mul_le_of_le_one_left _ (hw _ hi).2
    apply sub_nonneg.mpr
    rw [available,div_le_iff₀ p_pos,prizes]
    apply max_le (mul_nonneg (B.reward_nn (mem_filter.mp hi).1) p_pos.le)
    apply (sub_le_self _ B.fee).trans
    unfold face reward
    exact le_of_eq (by ring)
  rw [sum_sub_distrib,sum_sub_distrib] at h₁
  linarith only [he,ht,h₁]

end Brief
end
end R67.Era.Season.Scene
