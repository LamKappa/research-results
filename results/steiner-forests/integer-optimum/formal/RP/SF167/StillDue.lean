import RP.SF167.Contested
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
variable {I : Finset (Mask D)} {primary : Bool} {run : Finset V → Bool}


theorem inactive_desc (hv : ¬B.wanted R (style primary run J) J (letter g b))
    (hp : 0 < B.income R (style primary run J) J b.2) :
    (weight g F b=1 ∧ B.income R (style primary run J) J b.2 ≤ 1 ∧
      (primary=false → (B.state (letter g b)).hit=false)) ∨
    (style primary run J=.empty ∧ weight g F b=2 ∧ weight g (B.trunk R J) b=0 ∧
      B.income R (style primary run J) J b.2 ≤ 2) := by
  have hm : primary=false → style primary run J=.lists := fun h => by simp [style,h]
  generalize style primary run J = m at *
  unfold wanted letter at hv
  unfold income offerRate band classify at hp
  unfold income offerRate band classify weight letter
  cases m
  · change ¬ B.state (word g b.2) = .A at hv
    left
    rw [Stats.rate,ite_eq_right hv] at hp ⊢
    cases hc : (B.state (word g b.2)).hit <;>
      simp only [hc,Bool.false_eq_true,ite_false,ite_true] at hp <;>
      split_ifs at hp <;> norm_num [Stats.vector] at hp
    simp_all [Stats.vector]
  · left
    rw [Stats.rate,ite_eq_right hv] at hp ⊢
    split_ifs at hp <;> norm_num [Stats.vector] at hp
    simp_all [Stats.vector]
  rw [Stats.rate] at hp ⊢
  split_ifs at hp <;> norm_num [Stats.vector] at hp <;>
    simp_all [Stats.vector]

theorem when_not (hb : b ∈ book g T)
    (hs : I ⊆ B.chosen R (style primary run J) J)
    (he : ¬(B.folder R primary run).edgeCase J b.2)
    (ha : a.early (letter g b) J)
    (hi : letter g b ∉ B.chosen R (style primary run J) J) :
    p*B.income R (style primary run J) J b.2 ≤ B.money R primary run J I b := by
  let M := B.folder R primary run
  have hx : ¬B.wanted R (style primary run J) J (letter g b) := by
    intro hv
    exact hi (mem_filter.mpr ⟨listed a.clock hb,ha,hv,fun _ hd => M.unmarked he hd⟩)
  have h₀ := B.cash_parts R hb primary run J I
  by_cases ht : 0 < B.income R (style primary run J) J b.2
  · have hn : letter g b ∉ I := fun he => hi (hs he)
    obtain ⟨hr,hu⟩ := at_book.mp hb
    rcases B.inactive_desc R hx ht with ⟨hw,h₁,h₂⟩|⟨hm,hw,h₁,h₂⟩
    · have hy := M.tree_one hr hu (show J ∈ owners g P F (word g b.2) from
        ha.1.symm ▸ mem_singleton_self _)
        (hw.trans (by rw [show owners g P F (word g b.2)={J} from ha.1,card_singleton]))
      apply (mul_le_of_le_one_right p_pos.le h₁).trans
      apply B.single R hb hs he hn hy
      intro hp hh
      have hA : letter g b ∉ B.sets :=
        fun h => hx (by rw [show style primary run J=.lists from by simp [style,hp]]
                        exact (B.isA _).mpr h)
      have ha' := h₂ hp
      unfold state Price.Board.state at ha'
      rw [ite_eq_right hA] at ha'
      simp only [ite_eq_left hh] at ha'
      split at ha' <;> contradiction
    have hi₀ : I=∅ := eq_empty_of_forall_notMem fun i h => (B.chosen_ok R (hs h)).2.2.2 hm
    have he' : M.goods J I = B.trunk R J := by
      rw [hi₀,Docket.goods,Docket.wordsAt,empty_inter,Pouch.collected,biUnion_empty,union_empty]
      rfl
    have hc : ¬M.holdsAll J I b.2 := by
      intro hall
      have hv := card_le_card (show crossings g F b ⊆ crossings g (B.trunk R J) b by
        intro i hi
        rw [←he']
        exact mem_filter.mpr ⟨hall hi,(mem_filter.mp hi).2⟩)
      change weight g F b ≤ weight g (B.trunk R J) b at hv
      rw [hw,h₁] at hv
      contradiction
    apply (mul_le_mul_of_nonneg_left h₂ p_pos.le).trans
    rw [mul_comm]
    refine le_trans (M.two_or_none hr hu ha.1 hw ?_ hc) h₀.2.2.2
    rw [hi₀,Docket.wordsAt,empty_inter,Pouch.collected,biUnion_empty,union_empty]
    exact fun _ hd => M.unmarked he hd
  exact (mul_nonpos_of_nonneg_of_nonpos p_pos.le (le_of_not_gt ht)).trans h₀.1

end Brief
end
end R67.Era.Season.Scene
