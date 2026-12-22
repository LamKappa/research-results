import RP.SF167.PlanChoices
import RP.SF167.OwnedScores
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

variable {O : Finset (Finset V)} (D₀ : Comparison a cfg)

def times (i : Mask D) := insert (0:ℚ) ((owners g P F i).image B.exposure)
def peak (i : Mask D) := (B.times i).max' ⟨_,mem_insert_self ..⟩
def kept (i : Mask D) := Price.omega₀-B.peak i

theorem peak_at (hi : J ∈ owners g P F i) : B.exposure J ≤ B.peak i :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hi))

theorem peak_le {c} (hc : 0≤c) (hh : ∀ J ∈ owners g P F i,B.exposure J ≤ c) :
    B.peak i ≤ c := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with h|h
  · exact h.trans_le hc
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp h
  exact hh _ hJ

theorem exposure_pos (J) : 0 ≤ B.exposure J := add_nonneg (B.timing J).x (B.timing J).y
theorem peak_zero (i) : 0≤ B.peak i := le_max' _ _ (mem_insert_self ..)
theorem peak_bound (i) : B.peak i ≤ Price.omega₀ :=
  B.peak_le Price.posω (fun J _ => (B.timing J).total)
theorem base_nn (J : Finset V) : 0 ≤ B.baseTime J := sub_nonneg.mpr (B.timing J).total
theorem kept_bounds (i) : 0 ≤ B.kept i ∧ B.kept i ≤ 1 :=
  ⟨sub_nonneg.mpr (B.peak_bound i),(sub_le_self _ (B.peak_zero i)).trans Price.lowω.le⟩

theorem single_peak (hi : owners g P F i={J}) : B.peak i = B.exposure J :=
  le_antisymm (B.peak_le (B.exposure_pos J)
    (fun _ h => le_of_eq (congrArg _ (mem_singleton.mp (hi ▸ h)))))
    (B.peak_at (hi.symm ▸ mem_singleton_self _))

theorem positive_peak (hi : 0 < B.peak i) :
    ∃ J ∈ owners g P F i, B.peak i = B.exposure J := by
  have hm : B.peak i ∈ B.times i := max'_mem _ _
  obtain ⟨J,hJ,he⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left hi.ne')
  exact ⟨_,hJ,he.symm⟩

def anchorRevenue (D₀ : Comparison a cfg) (i : Mask D) :=
   (if i ∈ withinOwners a a.baseGroups then (1-Price.b₃-B.peak i)*B.s i else 0) +
   (if i ∈ withinOwners a D₀.other then Price.b₃*B.s i else 0) +
   (1-Price.omega₀)*B.shift i

theorem anchor_nn (hi : i ∈ g.labels P h) :
    0 ≤ B.anchorRevenue D₀ i := by
  have hv : 0 ≤ B.shift i := by unfold shift;split;exact le_max_left ..; exact le_rfl
  have h₀ : 0 ≤ 1-Price.b₃-B.peak i := by linarith only [B.peak_bound i,Price.firstMass]
  have hs := (B.amount hi).1
  apply add_nonneg _ (mul_nonneg (sub_nonneg.mpr Price.lowω.le) hv)
  apply add_nonneg <;> split
  · exact mul_nonneg h₀ hs
  · exact le_rfl
  · exact mul_nonneg Price.b0.le hs
  exact le_rfl

theorem anchor_identity :
    (∑ i ∈ g.labels P h,B.anchorRevenue D₀ i*g.publicTime P h i) =
      (1-Price.omega₀-Price.b₃)*(incomeKnown a a.baseGroups B.s+B.surplus)+
      Price.b₃*(incomeKnown a D₀.other B.s+B.surplus)+
      ∑ i ∈ withinOwners a a.baseGroups,B.kept i*B.reward i := by
  have hx (Q : Partition V) : (g.labels P h).filter (fun i => i ∈ withinOwners a Q)=
      withinOwners a Q := by rw [filter_mem_eq_inter]; exact inter_eq_right.mpr (filter_subset ..)
  have he (i : Mask D) :
      (1-Price.b₃-B.peak i)*B.s i*g.publicTime P h i =
       (1-Price.omega₀-Price.b₃)*(B.s i*g.publicTime P h i)+B.kept i*B.reward i := by
    unfold kept reward;ring
  simp only [anchorRevenue,add_mul,ite_mul,zero_mul,sum_add_distrib,←sum_filter,hx,he]
  simp only [incomeKnown,surplus,mul_assoc,←mul_sum]
  ring

include D₀ in
theorem partial_market [Nonempty V] :
    (∑ i ∈ withinOwners a a.baseGroups,B.kept i*B.reward i) ≤
      (∑ J,B.baseTime J*(B.capital R J-B.smooth R J))+2*ε*g.bill F := by
  have hh := B.layers R D₀.base true (B.runBest R) B.kept B.baseTime
    (fun i _ => B.kept_bounds i) B.base_nn (fun _ _ _ h => sub_le_sub_left (B.peak_at h) _)
  simpa only [offer,B.better R] using hh
end Brief
end
end R67.Era.Season.Scene
