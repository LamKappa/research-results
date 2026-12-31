import RP.SF167.DuoStandard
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
variable (D₀ : Comparison a cfg) (key : Mask D → D)


omit [Fintype E] [DecidableEq D] in
theorem deposit (a : Scene g P F h Y T) (hv : stranded a J b) :
    1-Price.Q ≤ arrival a b := by
  have hh := single_le_sum (f:=fun H => waiting a H b)
    (fun H _ => by unfold waiting;split <;> norm_num) (mem_univ J)
  rw [waiting,ite_eq_left hv] at hh
  exact le_mul_of_one_le_right (sub_nonneg.mpr Price.belowQ) hh

omit [Fintype E] [DecidableEq D] in
theorem stranded_one (a : Scene g P F h Y T) (hb : b ∈ book g T)
    (hm : mixed g P F (letter g b)) (hk : ¬a.known (letter g b))
    (he : nc g P F b=weight g F b) : 1-Price.Q ≤ arrival a b := by
  obtain ⟨J,hJ⟩ := (indistinct a hb hk).2.2
  exact deposit a ⟨hJ,hm,many_owners a hb hm hJ.1 he⟩

omit [Fintype E] [DecidableEq D] in
theorem at_forest (a : Scene g P F h Y T) (hb : b ∈ book g T)
    (hJ : J ∈ owners g P F (letter g b)) : 0 < weight g (tree g P F J) b := by
  obtain ⟨e,he,heJ⟩ := mem_image.mp (owners_seen a hb hJ)
  obtain ⟨hf,hx⟩ := mem_filter.mp he
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨hf,heJ⟩,hx⟩⟩

omit [Fintype E] [DecidableEq D] tune in
omit [Fintype D] in
theorem different_trees (hne : J≠K) :
    weight g (tree g P F J) b+weight g (tree g P F K) b ≤ weight g F b := by
  have hd : Disjoint (crossings g (tree g P F J) b) (crossings g (tree g P F K) b) := by
    apply disjoint_left.mpr
    intro e hj hk
    exact hne ((mem_filter.mp (mem_filter.mp hj).1).2.symm.trans
      (mem_filter.mp (mem_filter.mp hk).1).2)
  rw [show weight g (tree g P F J) b=(crossings g (tree g P F J) b).card from rfl,
    show weight g (tree g P F K) b=(crossings g (tree g P F K) b).card from rfl,
    ←card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset_filter _ tree_sub) (filter_subset_filter _ tree_sub))

theorem missing_fee (hb : b ∈ book g T) (hn : nc g P F b=2)
    (hk : ¬a.known (letter g b)) :
    Price.missingRelief (B.s (letter g b)) (Pricing.fraction g P h (letter g b))
      (B.kind (letter g b)).preferred ≤
      B.carry D₀ (letter g b)+arrival a b+extraWidth g F b := by
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have hc := B.carry_nn D₀ hi
  have ha := arrived_nn a b
  have hw := width_nn a hb hn
  have hm : mixed g P F (letter g b) := (by decide : 1<2).trans_eq hn.symm
  rw [Price.missingRelief,B.pref]
  split
  next hp =>
    by_cases ht : ∃ J ∈ owners g P F (letter g b), timely g P F T a.cap J (letter g b)
    · apply min_le_of_right_le
      have hg : switchable a (letter g b) := ⟨hk,hp,ht⟩
      rw [carry,anchorRevenue,shift,ite_eq_left hg]
      have he (Q : Partition V) : letter g b ∉ withinOwners a Q :=
        fun h => hk (mem_filter.mp h).2.1
      rw [ite_eq_right (he _),ite_eq_right (he _),zero_add,zero_add]
      have hh : 0 ≤ supplement D₀ (letter g b) := by unfold supplement;split <;> norm_num
      linarith only [hh,ha,hw]
    apply min_le_of_left_le
    by_cases hs : ∃ J,stranded a J b
    · obtain ⟨J,hJ⟩ := hs
      linarith only [hc,hw,deposit a hJ]
    have h₂ (J) (hJ : J ∈ owners g P F (letter g b)) :
        2 ≤ weight g (tree g P F J) b := by
      have hp := at_forest a hb hJ
      have hn : weight g (tree g P F J) b≠1 :=
        fun he => hs ⟨J,⟨hJ,fun hh => ht ⟨J,hJ,hh⟩⟩,hm,he⟩
      omega
    obtain ⟨J,K,hn,ho⟩ := card_eq_two.mp (show (owners g P F (letter g b)).card=2 from hn)
    have hw₄ : 4≤weight g F b :=
      le_trans (Nat.add_le_add (h₂ J (by simp [ho])) (h₂ K (by simp [ho]))) (different_trees hn)
    have hw₄' : (4:ℚ)≤weight g F b := by exact_mod_cast hw₄
    have ht := mul_le_mul_of_nonneg_right (show (1:ℚ)≤(weight g F b:ℚ)-3 by linarith only [hw₄'])
      (show 0 ≤ Price.C by norm_num [Price.C,Price.grid])
    rw [extraWidth,ite_eq_right (by omega : weight g F b≠2)]
    linarith only [ht,hc,ha,show 1-Price.Q ≤ Price.C by norm_num [Price.Q,Price.C,Price.grid]]
  exact add_nonneg (add_nonneg hc ha) hw

end Brief
end
end R67.Era.Season.Scene
