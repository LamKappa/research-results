import RP.SF167.TimingErrors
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


omit [Fintype E] [DecidableEq D] in
theorem basic_type : a.types.basic i ↔ a.basic i := by
  simp [types,Price.Split.basic,basic]
omit [Fintype E] [DecidableEq D] in
theorem early_type : a.types.early i ↔ ∃ J,a.early i J := by
  simp only [types,Price.Split.early,decide_eq_false_iff_not,decide_eq_true_eq]
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨J,hJ⟩ := card_eq_one.mp h₂
    exact ⟨J,hJ,fun h => h₁ h.1⟩
  rintro ⟨J,h₀,h₁⟩
  have h₃ := card_eq_one.mpr ⟨J,h₀⟩
  exact ⟨fun h => h₁ ⟨h,h₃⟩,h₃⟩

theorem reaches (hi : i ∈ g.labels P h) (he : B.panel.exception a.types i) :
    i ∈ univ.biUnion B.taxed := by
  obtain ⟨hh,j,hj,d,hd,hx⟩ := he
  obtain ⟨J,hJ⟩ := early_type.mp hh
  obtain ⟨hu,h₀⟩ := mem_filter.mp hj
  have h₁ : a.known j := of_decide_eq_true h₀
  have h₂ : j d ≠ 0 := (showList B.law).supported j hu d hd
  have ho : J ∈ owners g P F j := owner_iff.mpr ⟨d,h₂,private_name hJ.1 hx⟩
  exact mem_biUnion.mpr ⟨J,mem_univ _,mem_filter.mpr
    ⟨hi,hJ,j,mem_filter.mpr ⟨hu,h₁,ho⟩,d,hd,hx⟩⟩

theorem early_hit :
    (∑ i ∈ g.labels P h, B.panel.cutException a.types i) ≤ ε*g.bill F := by
  let E₀ := (g.labels P h).filter (B.panel.exception a.types)
  have h₀ : E₀ ⊆ univ.biUnion B.taxed :=
    fun _ h => B.reaches (mem_filter.mp h).1 (mem_filter.mp h).2
  have h₁ := sum_le_sum_of_subset_of_nonneg (f:=g.publicTime P h) h₀
    (fun _ _ _ => g.public_nn ..)
  have h₂ := (bi_cost _ (g.public_nn P h) B.taxed univ).trans
    (sum_le_sum fun J _ => B.taxed_bound J)
  rw [←mul_sum] at h₂
  have hp : 0 ≤ B.frequency := by unfold frequency;positivity
  unfold Price.Board.cutException
  rw [←sum_filter]
  apply (h₁.trans h₂).trans
  apply (mul_le_mul_of_nonneg_left a.small (mul_nonneg (by norm_num) hp)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right B.small_time.1 (g.bill_nn _)

theorem movement :
    (∑ i ∈ g.labels P h,B.move i*g.publicTime P h i) ≤ 7*ε*g.bill F+4*a.lost B.menu := by
  have ht : (∑ i ∈ g.labels P h,B.panel.absent a.types i)=a.lost B.menu := by
    refine sum_congr rfl fun i _ => ?_
    simp only [Price.Board.absent,Price.Board.lost,basic_type]
    rfl
  have hx := B.panel.bounded A a.types B.sets (B.panel.optimal A)
  apply hx.trans
  rw [mul_assoc,←ht]
  exact add_le_add (mul_le_mul_of_nonneg_left B.early_hit (by norm_num)) le_rfl

theorem move_early (hi : a.early i J) :
    B.move i = Price.Stats.transferAt (B.kind i) (B.state i) (B.base i) (B.s i)
      (Pricing.fraction g P h i) := by
  have hh := early_type.mpr ⟨_,hi⟩
  simp [move,Price.transfer,Price.Stats.transferAt,hh.1,hh.2]

theorem move_basic (hi : a.basic i) :
    B.move i = (B.base i).bonus (B.state i) := by
  have h := basic_type.mpr hi
  simp [move,Price.transfer,h.1,h.2]

theorem move_mixed (hi : 1<(owners g P F i).card) :
    B.move i = -(B.base i).loan (B.state i) -
      (if a.known i then 0 else (B.base i).grant (B.state i) (Pricing.fraction g P h i)) := by
  have h₀ : (owners g P F i).card ≠ 1 := hi.ne'
  by_cases hk : a.known i <;> simp [move,Price.transfer,types,h₀,hk]
end Brief
end
end R67.Era.Season.Scene
