import RP.SF167.SingleChair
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


theorem alert_nn (i : Mask D) : 0≤Price.alert (B.kind i) (B.s i) := by
  unfold Price.alert
  split
  next he =>
    have h₀ : r ≤ B.s i := by
      by_contra! ht
      rw [kind,Price.Board.kind,Price.chooseKind] at he
      have hs : B.panel.s i < r := ht
      rw [ite_eq_left hs,ite_eq_left hs] at he
      split at he <;> contradiction
    exact mul_nonneg (sub_nonneg.mpr h₀) (by norm_num [Price.floorV,Price.grid])
  exact le_rfl

theorem early_income (hi : i ∈ young a J) :
    0 ≤ B.inflow R D₀ key i := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  have hv := Stats.forecast (B.counts_valid R J i) (B.alert_nn i) (B.price_ok h₁)
  have h₃ : B.clean i+Price.C*more g F T i + B.youngPay R J i =
      (B.counts R J i).ordinaryCost (B.s i) (B.price i).v
        (Price.Stats.transferAt (B.kind i) (B.state i) (B.base i) (B.s i) (Pricing.fraction g P h i))
       +(B.counts R J i).supportCash (B.kind i) (B.state i) (B.s i) (Pricing.fraction g P h i) := by
    have hu := B.duration_eq R J i
    have hd := B.more_eq R J i
    have hx : (B.counts R J i).one=singleTime g F T i := profile_one ..
    have hm : (B.counts R J i).across+(B.counts R J i).away+(B.counts R J i).many =
        nonSingle g F T i := by
      unfold Stats.total at hu
      linarith only [hu,hx,two_parts a i]
    rw [clean,B.move_early h₂,Stats.ordinaryCost,←hm,hu,hx,hd]
    unfold v youngPay
    ring
  rw [←h₃] at hv
  have h₄ := mul_nonneg (B.anchor_nn D₀ h₁) (g.public_nn P h i)
  have h₅ : 0 ≤ total (timesOf g T i) B.extraCash := total.nn fun _ _ => B.extra_nn _
  have hn : i ∉ a.pureWords J := fun h => h₂.2 (mem_filter.mp h).2.1
  rw [inflow,B.pure_split R h₂.1,ite_eq_left hi,ite_eq_right hn]
  linarith only [hv,h₄,h₅,B.clean_bound key h₁]

theorem anchor_value (hi : i ∈ a.pureWords J) :
    (1-B.exposure J)*B.s i ≤ B.anchorRevenue D₀ i := by
  obtain ⟨hi',hk,ho⟩ := mem_filter.mp hi
  have h₁ : i ∈ withinOwners a a.baseGroups := mem_filter.mpr
    ⟨hi',hk.1,same_pure D₀.base ho⟩
  have h₂ : i ∈ withinOwners a D₀.other := mem_filter.mpr
    ⟨hi',hk.1,same_pure D₀.matchRows.group ho⟩
  have hx : ¬switchable a i := fun h => h.1 hk.1
  rw [anchorRevenue,ite_eq_left h₁,ite_eq_left h₂,B.single_peak ho,shift,ite_eq_right hx]
  exact le_of_eq (by ring)

def firstPrice (i : Mask D) :=
  Price.H (B.s i) ((B.base i).bonus (B.state i)) (B.v i)
def otherPrice (i : Mask D) :=
  Price.B (B.s i) ((B.base i).bonus (B.state i)) (B.v i)

def basicIncome (J : Finset V) (i : Mask D) :=
  B.firstPrice i * singleTime g F T i + B.otherPrice i * nonSingle g F T i -
    B.exposure J*B.reward i + B.basicPay J i

theorem basic_bound (hi : i ∈ a.pureWords J) :
    B.basicIncome J i ≤ B.inflow R D₀ key i := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hi
  have he : i ∉ young a J := fun h => (mem_filter.mp h).2.2 h₂
  have h₄ := mul_le_mul_of_nonneg_right Price.extraSlack (nonnegative_more (g:=g) (F:=F) (T:=T) i)
  have hs := B.clean_bound key h₁
  have ha := mul_le_mul_of_nonneg_right (B.anchor_value D₀ hi) (g.public_nn P h i)
  rw [inflow,B.pure_split R h₃,ite_eq_right he,ite_eq_left hi]
  rw [clean,B.move_basic h₂] at hs
  unfold basicIncome firstPrice otherPrice Price.H Price.B reward
  have h₅ := two_parts a i
  linarith only [h₄,hs,ha,congrArg (fun x => B.s i*x) h₅,
    congrArg (fun x => ((B.base i).bonus (B.state i))*x) h₅,
    congrArg (fun x => B.s i*B.v i*x) h₅]

end Brief
end
end R67.Era.Season.Scene
