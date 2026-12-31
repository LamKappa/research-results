import RP.SF167.UpgradeAccount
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


theorem upgrade (J : Finset V) :
    (B.phase J).z * (B.upgradedReturn J + (B.totals R J+B.reserve R J)) ≤
    (B.phase J).z * (B.capital R J+excess a J)+B.readyFunds J := by
  have h₀ := B.timing J
  rcases h₀.z.eq_or_lt with he|he
  · rw [←he,zero_mul,zero_mul,zero_add]
    exact B.ready_nn J
  have ht := (B.upgrades (.inl he)).1
  have hsub : (R.bid J).buy ⊆ tree g P F J := by
    intro e hv
    obtain ⟨h,d,hd,hy⟩ := mem_filter.mp ((R.special J ht).sub hv)
    exact mem_filter.mpr ⟨h,(g.owned a.minimal a.routing h hy).symm.trans (R.owner J d hd)⟩
  have h₁ := total.le (A:=book g T) fun _ hb => B.upgrade_step R ht hb
  rw [total.scale,total.add,sum_must,total.add,total.scale,total.add,total.add] at h₁
  have hw := tracked a.clock a.history hsub
  change total (book g T) (unused g P F J (R.bid J).buy)+g.bill (R.bid J).buy ≤ _ at hw
  have hprice := B.upgrade_cost R ht
  dsimp only at hprice
  have h₃ : B.reward (finalMask g P F T J)+(∑ i ∈ a.designated B.v J,B.reward i)+
      B.expenses R J+total (book g T) (unused g P F J (R.bid J).buy) ≤ B.capital R J := by
    apply le_of_mul_le_mul_left _ p_pos
    linarith only [mul_le_mul_of_nonneg_left hw p_pos.le,hprice]
  rw [← (B.three_modes R J).2.2]
  unfold upgradedReturn earnings excess readyFunds
  unfold expenses at h₃
  linarith only [h₁,mul_le_mul_of_nonneg_left h₃ he.le]

theorem filtered (J : Finset V) :
    B.biasTime J*(B.oddReturn J+B.oddSmooth R J) ≤ B.biasTime J*(B.capital R J+excess a J) := by
  have ht := B.timing J
  rcases ht.y.eq_or_lt with he|he
  · have hh : B.biasTime J=0 := by unfold biasTime;linarith only [he,ht.z,ht.sub]
    rw [hh,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (B.odds R he) (sub_nonneg.mpr ht.sub)

def assignedFunds (J : Finset V) :=
  B.wholeEarly R J + (1-Price.Q)*slack a J + (B.phase J).x*emptyDue a J+
    B.biasTime J*B.oddReturn J+(B.phase J).z*B.upgradedReturn J

theorem same_owner (J) :
    B.assignedFunds R J ≤ B.quoted R J + 2*Price.omega₀*excess a J+B.readyFunds J := by
  have he := B.timing J
  have hx := mul_le_mul_of_nonneg_left (B.idle_bound R J) he.x
  have h₀ := B.filtered R J
  have h₁ := B.upgrade R J
  have h₂ := B.balance_early R J
  have h₃ : 2*(B.phase J).x+(B.phase J).y ≤ 2*Price.omega₀ := by
    linarith only [he.y,he.total]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (excess_nn a J)
  unfold assignedFunds quoted baseTime exposure
  unfold biasTime at h₀ h₂ ⊢
  linarith only [hx,h₀,h₁,h₂,h₄]

theorem global_cost [Nonempty V] (D₀ : Comparison a cfg) (ht : tiny ≤ ε) :
    (∑ i ∈ g.labels P h,B.anchorRevenue D₀ i*g.publicTime P h i)+
      (∑ J,B.assignedFunds R J) ≤
    g.bill F+114*ε*g.bill F+(∑ J,(2*Price.omega₀*excess a J+B.readyFunds J)) := by
  have hv := sum_le_sum (s:=univ) fun J _ => B.same_owner R J
  rw [sum_add_distrib,sum_add_distrib] at hv
  rw [sum_add_distrib]
  linarith only [hv,B.full_cost R D₀,B.capital_max R ht]
end Brief
end
end R67.Era.Season.Scene
