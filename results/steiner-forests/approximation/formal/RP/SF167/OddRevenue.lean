import RP.SF167.PureBudget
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


def oddReturn (J : Finset V) :=
  B.reward (finalMask g P F T J) + nonSingle g F T (finalMask g P F T J) +
    ∑ i ∈ otherBasic a J,averageSaving g P F h T i

theorem cap_rank (hi : i ∈ exclusive g P F h J) :
    p*g.bill (tree g P F J)+p*B.expenses R J+B.tol ≤ p*B.capital R J := by
  have he : 1 ≤ ((exclusive g P F h J).card:ℚ) := Nat.one_le_cast.mpr
    (card_pos.mpr ⟨_,hi⟩)
  rw [capital_rule]
  linarith only [mul_le_mul_of_nonneg_right he B.fee, mul_nonneg eps_pos.le (g.bill_nn (tree g P F J))]

theorem per_mask (u : Mask D) (hs : 0 < (B.phase J).y) :
    B.reward (finalMask g P F T J) + B.oddSmooth R J +
    total (book g T) (B.maskRequest R J (B.stronger R J) u) ≤ B.capital R J+excess a J := by
  let go := B.stronger R J
  let L := B.contracted R J go u
  have h₀ := tracked a.clock a.history (B.in_tree R (J:=J) go u)
  have h₁ := B.all_spare R J u (B.chargeable R J go u)
    (fun b h => (B.chargeable_bound R J go u h).1) (by
      intro b _ hn
      exact ite_eq_right fun h => hn (mem_filter.mp h).2.1.1)
  have h₂ := total.le (A:=book g T) fun _ h => (B.chargeable_bound R J go u h).2
  rw [total.add] at h₂
  change total (book g T) (unused g P F J L) + g.bill L ≤ _ at h₀
  have hh := mem_filter.mp (head_basic (a:=a) (B.shrink_ok hs).1)
  have hm := B.cap_rank R (mem_filter.mpr ⟨hh.1,hh.2.2⟩ :
    finalMask g P F T J ∈ exclusive g P F h J)
  have hd : B.oddSmooth R J+total (book g T) (B.maskRequest R J go u)+g.bill L ≤
      g.bill (tree g P F J)+B.expenses R J+excess a J := by
    unfold excess
    linarith only [h₀,h₁,h₂]
  apply le_of_mul_le_mul_left _ p_pos
  linarith! only [B.rank_price R go u hs,mul_le_mul_of_nonneg_left hd p_pos.le,hm]

theorem average_row (J : Finset V) (go : Bool) :
    (fair D).avg (fun u => total (book g T) (B.maskRequest R J go u)) =
    ∑ i ∈ a.pureWords J,B.actualSaving R J go i := by
  rw [total_avg,total.split a.clock]
  have hs : a.pureWords J ⊆ g.labels P h := filter_subset ..
  rw [←inter_eq_right.mpr hs,←filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases he : i ∈ a.pureWords J
  · rw [ite_eq_left he,actualSaving]
    apply total.eq
    intro b hb
    simp only [maskRequest,(mem_times.mp hb).2,ite_eq_left he]
    unfold expectedAt chance
    split
    next => rw [Mass.sub,Mass.const]
    next => simp
  rw [ite_eq_right he]
  exact sum_eq_zero fun b hb => by simp [maskRequest,(mem_times.mp hb).2,he,Mass.const]

theorem odds (hs : 0 < (B.phase J).y) :
    B.oddReturn J+B.oddSmooth R J ≤ B.capital R J+excess a J := by
  obtain ⟨h₁,h₂⟩ := B.shrink_ok hs
  let go := B.stronger R J
  have hv := (fair D).mono (fun u => B.per_mask R u hs)
  rw [Mass.const,Mass.add,Mass.const,B.average_row R] at hv
  have hh : B.actualSaving R J go (finalMask g P F T J)=
      nonSingle g F T (finalMask g P F T J) := by
    have he : B.chance R J go (finalMask g P F T J)=1 :=
      B.bright_rate R h₂ (live_first (a:=a) h₁)
    rw [actualSaving,he]
    apply total.eq
    intro b _
    unfold expectedAt;split <;> simp
  have hq := sum_erase_add (a.pureWords J) (B.actualSaving R J go)
    (head_basic (a:=a) h₁)
  rw [hh] at hq
  unfold oddReturn
  linarith! only [hv,hq,B.no_duplicate R h₁ h₂ go]
end Brief
end
end R67.Era.Season.Scene
