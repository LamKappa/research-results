import RP.SF167.OtherAnchor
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


def faceCap (a : Scene g P F h Y T) (b : Occ V E) :=
  ((faces g P F h T b).card:ℚ)*(1-twoShare a b)*Price.K
def futureCap (_a : Scene g P F h Y T) (b : Occ V E) :=
  2*((future g P F h T b).card:ℚ)*Price.K/3
def unusedFace (b : Occ V E) (J : Finset V) :=
  (1-twoShare a b)*(Price.K-(B.phase J).positive)+
    twoShare a b*Price.R*(B.phase J).y
def reserveFace (b : Occ V E) := faceCap a b+B.extraCash b-B.faceDue b
def reserveLater (b : Occ V E) := futureCap a b-B.earlyDue b
def balancePeak (b : Occ V E) := B.reserveFace b+B.reserveLater b+B.extraTime b

theorem reserve_le (hb : b ∈ book g T) (hm : mixed g P F (letter g b)) :
    (∑ J ∈ faces g P F h T b,B.unusedFace b J) ≤ B.reserveFace b := by
  have he : (∑ J ∈ faces g P F h T b,B.unusedFace b J)=
      faceCap a b+twoShare a b*B.facePool b-B.faceDue b := by
    rw [faceCap,facePool,faceDue,mul_assoc,←nsmul_eq_mul,←sum_const,mul_sum,
      ←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro J _
    unfold unusedFace
    ring
  rw [he,reserveFace]
  exact sub_le_sub (add_le_add le_rfl (B.pair_collect hb hm)) le_rfl

theorem unused_nn (b) (J) : 0≤B.unusedFace b J := by
  have hr : 0 ≤ Price.R := by norm_num [Price.R,quoteCap]
  have ht := B.timing J
  have hq := share_bounds a b
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr ht.cap))
    (mul_nonneg (mul_nonneg hq.1 hr) ht.y)
theorem reserve_ok (hb : b ∈ book g T) (hm : mixed g P F (letter g b)) :
    0≤B.reserveFace b ∧ 0≤B.reserveLater b ∧ 0≤B.balancePeak b := by
  have hf := (sum_nonneg fun J _ => B.unused_nn b J).trans (B.reserve_le hb hm)
  have he := sub_nonneg.mpr (B.next_cap b)
  exact ⟨hf,he,add_nonneg (add_nonneg hf he) (B.extra_time_nn b)⟩

theorem extra_time_ge (hJ : J ∈ sites g P F b) (hc : chosenLast g P F h T J) :
    (B.phase J).x ≤ B.extraTime b :=
  single_le_sum (f:=fun L => (B.phase L).x) (fun L _ => (B.timing L).x)
    (show J ∈ activeSites g P F h T b from mem_filter.mpr ⟨hJ,hc⟩)

theorem peak_early (hb : b ∈ book g T) (hm : mixed g P F (letter g b))
    (hJ : J ∈ future g P F h T b) :
    B.s (letter g b)*B.exposure J ≤
      Price.earlyLoss (B.s (letter g b)) (B.phase J)+B.balancePeak b := by
  have he : future g P F h T b={J} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hJ)
    ((site_counts a hb).2.2.1.trans_eq (card_singleton J).symm)).symm
  have ht := B.extra_time_ge (b:=b) (after_face.mp hJ).1 (after_face.mp hJ).2.2
  rw [exposure,Price.earlyLoss,balancePeak,reserveLater,futureCap,earlyDue,he,sum_singleton,
    card_singleton,Nat.cast_one]
  linarith only [ht,(B.reserve_ok hb hm).1]

theorem peak_face (hb : b ∈ book g T) (hm : mixed g P F (letter g b))
    (hJ : J ∈ faces g P F h T b) :
    B.s (letter g b)*B.exposure J ≤
      Price.finalLoss (B.s (letter g b)) (twoShare a b)
        (B.kind (letter g b)).preferred (B.phase J)+B.balancePeak b := by
  have hx := B.extra_time_ge (b:=b) (at_face.mp hJ).1 (at_face.mp hJ).2.2
  have hp := (single_le_sum (f:=B.unusedFace b) (fun L _ => B.unused_nn b L)
    hJ).trans (B.reserve_le hb hm)
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have ho := (B.reserve_ok hb hm).2.1
  have hy := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (B.amount hi).2 (B.timing J).y) (share_bounds a b).1
  have he : (if (B.kind (letter g b)).preferred then 0 else B.s (letter g b)*(B.phase J).y) =
      B.s (letter g b)*(B.phase J).y := by
    split
    next hv => rw [B.no_overlap hb hm hJ hv,mul_zero]
    rfl
  rw [exposure,Price.finalLoss,he,balancePeak]
  unfold unusedFace at hp
  linarith only [hx,hp,hy,ho]

end Brief
end
end R67.Era.Season.Scene
