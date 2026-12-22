import RP.SF167.SparseClaims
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
variable {go : Bool}


theorem paid_once (hb : b ∈ book g T) (hm : ¬B.rootTouch R J b.2)
    (hu : letter g b ∉ B.liveAct R J)
    (hw : weight g (tree g P F J) b=1) (u : Mask D) :
    1 ≤ unused g P F J (B.contracted R J true u) b + B.collateral R J true (letter g b) := by
  obtain ⟨ht,hU⟩ := at_book.mp hb
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < weight g (tree g P F J) b by omega)
  by_cases hx : e ∈ B.contracted R J true u
  · have he' (d : D) (hd : a.paths e d ≠ 0) : letter g b d ≠ 0 :=
      (B.folder R false (fun _ => false)).pay_named ht hU hw he hd
    obtain ⟨_,⟨d,hd,ha⟩|⟨j,hj,hv⟩⟩ := B.origin R u hx
    · exact (he' d ha (B.root_miss R hm (R.includes J hd))).elim
    have hl : j ∈ B.liveAct R J :=
      mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.2.1⟩
    exact le_add_of_nonneg_of_le (unused_nn ..)
      (B.compensate R hj (fun h => hu (h ▸ hl)) (he' _ hv))
  exact le_add_of_le_of_nonneg (one_left he hx) (B.collateral_nn ..)

theorem active_spare (hb : b ∈ book g T) (hm : ¬B.rootTouch R J b.2)
    (hi : letter g b ∈ B.liveAct R J) (hw : weight g F b=2) (u : Mask D) :
    1 ≤ unused g P F J (B.contracted R J true u) b := by
  obtain ⟨ht,hu⟩ := at_book.mp hb
  obtain ⟨hy,hg⟩ := mem_filter.mp hi
  have hq := (mem_filter.mp hy).2
  have hx : letter g b ∈ B.activate R J true :=
    mem_filter.mpr ⟨hy,rfl,hg,B.root_free R hm⟩
  have hp := ne_zero_of_eq_one (B.active_read R hx u)
  obtain ⟨e,he,hz⟩ := one_of_two a.clock a.routing hb hw hp
  have he' := (B.folder R false (fun _ => false)).primary_share ht hu hq.1 hw.le he
  exact one_left (mem_filter.mpr ⟨he',(mem_filter.mp he).2⟩) hz

theorem early_spare (hb : b ∈ book g T) (J : Finset V) (go : Bool) (u : Mask D) :
    B.mustPay R J go b ≤ unused g P F J (B.contracted R J go u) b+
      B.lossAt R J b+B.collateral R J go (letter g b) := by
  have hn := B.collateral_nn R J go (letter g b)
  have hx := unused_nn g P F J (B.contracted R J go u) b
  have hz := B.loss_nn R b J
  by_cases he : 0 < B.mustPay R J go b
  · obtain ⟨ha,hc⟩ := B.active_reason R hb he
    by_cases hm : B.rootTouch R J b.2
    · exact hc.trans (by rw [B.cap_missed R hb ha hm]; linarith only [hn,hx])
    cases go
    · exact le_add_of_le_of_nonneg (B.rests R hb (B.without R u)) hn
    simp only [mustPay,ite_true] at he ⊢
    by_cases hi : letter g b ∈ B.liveAct R J
    · rw [ite_eq_left hi] at he ⊢
      split at he
      next hw =>
        rw [ite_eq_left hw]
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (B.active_spare R hb hm hi hw u) hz) hn
      exact (lt_irrefl _ he).elim
    rw [ite_eq_right hi] at he ⊢
    obtain ⟨_,hw,h₁⟩ := B.idle_single R hb he
    linarith only [B.paid_once R hb hm hi hw u,h₁,hz]
  exact (le_of_not_gt he).trans (add_nonneg (add_nonneg hx hz) hn)

theorem spare_budget (hb : b ∈ book g T) (hk : a.known (letter g b))
    (J) (go : Bool) : B.mustPay R J go b ≤ 0 :=
  le_of_not_gt (fun h => (B.active_reason R hb h).1.2 (hk _ (B.active_reason R hb h).1.1))

theorem all_spare (J : Finset V) (u : Mask D)
    (w : Occ V E → ℚ)
    (hx : ∀ b ∈ book g T, w b ≤ unused g P F J (B.contracted R J (B.stronger R J) u) b)
    (hn : ∀ b ∈ book g T, ¬a.known (letter g b) → w b = 0) :
    B.oddSmooth R J + total (book g T) w ≤
       total (book g T) (unused g P F J (B.contracted R J (B.stronger R J) u)) + B.expenses R J := by
  let l := B.stronger R J
  let L := B.contracted R J l u
  have hv (b) (hb : b ∈ book g T) :
      B.mustPay R J l b + w b ≤ unused g P F J L b+B.lossAt R J b+
        B.collateral R J l (letter g b) := by
    by_cases hk : a.known (letter g b)
    · exact (add_le_of_nonpos_left (B.spare_budget R hb hk J l)).trans
        (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (hx _ hb) (B.loss_nn ..)) (B.collateral_nn ..))
    rw [hn b hb hk,add_zero]
    exact B.early_spare R hb J l u
  have hq := total.le hv
  rw [total.add,total.add,total.add] at hq
  unfold expenses
  linarith! only [hq,B.scheduled R J]

end Brief
end
end R67.Era.Season.Scene
