import RP.SF165.Stop.Priority
import RP.SF167.EulerRent

/-! Discounted replay. At each tick the priority-maximal active leader
in every paid class must still be funded. This is also true for zero ticks. -/

namespace R65.Stop
noncomputable section
open R67 R67.Net Finset
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P Q F : Finset E} {h : History E}
    {O S B : Finset V} {p q : V → ℚ} {rank : V → ℕ}
    {Z : Finset (TrialID V E)} {t : ℚ}

/-- The grantor must be reachable using actual declared trial links. -/
def Grant (g : Net V E D) (O : Finset V) (rank : V → ℕ)
    (Z : Finset (TrialID V E)) (p q : V → ℚ) : Prop :=
  ∀ x, q x < p x → ∃ y ∈ O, rank x ≤ rank y ∧ p y ≤ q x ∧ g.overlay.walk Z x y

def funded (t : ℚ) (q : V → ℚ) := univ.filter fun x => 2*t ≤ q x
def rest (t : ℚ) (q : V → ℚ) (x : V) := max 0 (q x - 2*t)

theorem paid_rent (g : Net V E D) (ht : 0 ≤ t) (hq : ∀ x, 0 ≤ q x) (P : Finset E) :
    g.rent P (rest t q) + 2*t*(g.spread P (funded t q) : ℚ) ≤ g.rent P q := by
  have hz : ∀ x ∉ funded t q, rest t q x = 0 := by
    intro x hx
    have hn : ¬2*t ≤ q x := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact max_eq_left (sub_nonpos.mpr (not_le.mp hn).le)
  rw [← g.rent_pay (p:=rest t q) ht (fun _ => le_max_left _ _) hz]
  apply g.rent_dom
  intro x
  unfold payNow
  split
  next hx => rw [rest,max_eq_right (sub_nonneg.mpr (mem_filter.mp hx).2),sub_add_cancel]
  next hx => rw [hz x hx,add_zero]; exact hq _

omit [Fintype V] in
theorem Grant.residual (a : Grant g O rank Z (payNow t S p) q)
    (hz : ∀ x ∉ S, p x = 0) : Grant g O rank Z p (rest t q) := by
  intro x hx
  have hxp : 0 < p x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxs : x ∈ S := by
    by_contra hn
    exact hxp.ne' (hz x hn)
  have hlt : q x < payNow t S p x := by
    rw [payNow,ite_eq_left hxs]
    exact (sub_lt_iff_lt_add).mp (lt_of_le_of_lt (le_max_right _ _) hx)
  obtain ⟨y,hy,hr,hpy,hw⟩ := a _ hlt
  refine ⟨y,hy,hr,?_,hw⟩
  by_cases hs : y ∈ S
  · rw [payNow,ite_eq_left hs] at hpy
    exact (le_sub_iff_add_le.mpr hpy).trans (le_max_right _ _)
  exact (hz y hs).trans_le (le_max_left _ _)

theorem retained (a : Grant g O rank Z (payNow t S p) q)
    (hr : Retires g O rank P S) (hn : ∀ x, 0 ≤ p x)
    (hp : P ⊆ Q) (hz : Z.toLeft ⊆ Q) :
    let W := realIds V Q ∪ g.waiting P Z
    S.image (g.overlay.block W) ⊆ (funded t q).image (g.overlay.block W) := by
  intro W A ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  let U := S.filter fun y => g.overlay.walk W y x
  obtain ⟨v,hv,hmax⟩ := exists_max_image U rank
    ⟨x,mem_filter.mpr ⟨hx,g.overlay.walk_self _ _⟩⟩
  obtain ⟨hs,hw⟩ := mem_filter.mp hv
  refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,g.overlay.block_eq.mpr hw⟩
  by_contra! hlow
  have hlt : q v < payNow t S p v := by
    rw [payNow,ite_eq_left hs]
    exact hlow.trans_le (le_add_of_nonneg_left (hn _))
  obtain ⟨y,hy,hry,hpy,hvy⟩ := a _ hlt
  have hys : y ∉ S := by
    intro hm
    rw [payNow,ite_eq_left hm] at hpy
    exact hlow.not_ge ((le_add_of_nonneg_left (hn _)).trans hpy)
  obtain ⟨z,hz',hyz,hgt⟩ := hr v hs y (fun e => hys (e ▸ hs)) hry hy hys
  have hzy : g.overlay.walk W z y := g.overlay.lift_walk
    (g.real_walk.mpr (g.lift_walk (g.walk_symm hyz) hp)) subset_union_left
  exact hgt.not_ge (hmax z (mem_filter.mpr ⟨hz',g.overlay.walk_trans hzy
    (g.overlay.walk_trans (g.overlay.walk_symm (g.paired_now hp hz hvy)) hw)⟩))

theorem retained_card (a : Grant g O rank Z (payNow t S p) q)
    (hr : Retires g O rank P S) (hn : ∀ x, 0 ≤ p x) (hl : g.Leaders P S)
    (hp : P ⊆ Q) (hz : Z.toLeft ⊆ Q) :
    (g.awake P Q).card ≤ g.overlay.spread Z (funded t q) + (g.waiting P Z).card := by
  rw [← g.leaders_cover hl hp]
  change g.spread Q S ≤ _
  rw [← g.old_spread]
  refine (g.overlay.spread_union _ (g.waiting P Z) _).trans (Nat.add_le_add_right ?_ _)
  exact (card_le_card (retained a hr hn hp hz)).trans
    (g.overlay.spread_anti (fun _ _ _ _ => g.paired_now hp hz))

theorem replay_bill (r : Priority g O rank P h S p) (a : Grant g O rank Z p q)
    (hn : ∀ x, 0 ≤ q x) (hp : P ⊆ Q) (hz : Z.toLeft ⊆ Q) :
    2*g.replayTime h P Q ≤ g.ghostBill h P Z + g.overlay.rent Z q := by
  induction r generalizing Q q with
  | @done P _ =>
    have hu : ∀ e ∈ Z, g.virtualFee .done P e = 0 := by
      intro e _
      rcases e with e|⟨x,y⟩ <;> simp [virtualFee,untilJoined]
    rw [replayTime,ghostBill,sum_eq_zero hu,mul_zero,zero_add]
    exact sum_nonneg fun _ _ => peak_nn _ _
  | @tick P i t h S B p ht hl hr hsub tail ih =>
    obtain ⟨hn',he,_⟩ := g.prize_balance tail.roster
    have ha := retained_card a hr hn' hl hp hz
    have hc : ((g.awake P Q).card:ℚ) ≤ g.overlay.spread Z (funded t q) +
        ((g.waiting P Z).card:ℚ) := by exact_mod_cast ha
    have hd := ih (a.residual fun x hx => he _ (fun h => hx (hsub h)))
      (fun _ => le_max_left _ _) (insert_subset_insert i hp) (hz.trans (subset_insert i Q))
    have hb := paid_rent g.overlay ht hn Z
    rw [replayTime,g.virtual_add]
    unfold waiting at hc
    linarith only [hd,hb,mul_le_mul_of_nonneg_left hc ht]

theorem deliver (hh : g.Progress P g.cost h) (r : Priority g O rank P h S p)
    (a : Grant g O rank Z p q) (hn : ∀ x, 0 ≤ q x) :
    g.completes P (g.delivery h P Z) ∧
    g.bill (g.delivery h P Z) ≤ g.realBill P Z + g.ghostBill h P Z + g.overlay.rent Z q := by
  obtain ⟨hm,hc⟩ := g.replay_result hh (subset_union_left (s₂:=ship P Z))
  have hs : Z.toLeft ⊆ P ∪ ship P Z := by
    intro e he
    by_cases h : e ∈ P
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  refine ⟨g.completes_add hm.serves,?_⟩
  rw [g.shipped,add_assoc]
  exact (g.union_le _ _).trans (add_le_add le_rfl
    (hc.trans (replay_bill r a hn subset_union_left hs)))

end
end R65.Stop
