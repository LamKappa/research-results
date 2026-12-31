import RP.SF167.PureInflow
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

def θ (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E)) (J : Finset V) :=
  let i := finalMask g P F T J
  if Pricing.priority g P h i then (1:ℚ)
  else g.publicTime P h i / (2*age g P F T J-g.publicTime P h i)
def adjust (J : Finset V) :=
  (B.phase J).c * θ g P F h T J
def denomination (J : Finset V) := B.adjust J+
  Pricing.fraction g P h (finalMask g P F T J)*(B.phase J).c

omit [Fintype E] [DecidableEq D] in
theorem same_lifetime (a : Scene g P F h Y T) (hJ : chosenLast g P F h T J) :
    g.lastVisit P h (finalMask g P F T J)=age g P F T J := by
  obtain ⟨d,hd,he⟩ := last_paid a.history (last_posted a.clock (qualified a.clock hJ).1)
  rw [he,Net.death,use_name a.clock a.history,(last_iff.mp hd).2]

omit [Fintype E] [DecidableEq D] in
theorem equiv_age (a : Scene g P F h Y T) (hd : finalMask g P F T J d≠0) :
    g.death P h d=age g P F T J := by
  rw [Net.death,use_name a.clock a.history,(last_iff.mp hd).2]

omit [Fintype E] [DecidableEq D] in
theorem calm_time (a : Scene g P F h Y T) (hJ : chosenLast g P F h T J)
    (hp : Pricing.priority g P h (finalMask g P F T J)=false) :
    0 < g.publicTime P h (finalMask g P F T J) ∧
    g.publicTime P h (finalMask g P F T J) ≤ age g P F T J := by
  have he := last_posted a.clock (qualified a.clock hJ).1
  rw [Pricing.priority,decide_eq_false_iff_not,same_lifetime a hJ] at hp
  exact ⟨Net.exposure_iff.mpr he,le_of_not_gt hp⟩

omit [Fintype E] [DecidableEq D] in
theorem theta_range (a : Scene g P F h Y T) (hJ : chosenLast g P F h T J) :
    0 < θ g P F h T J ∧ θ g P F h T J ≤ 1 := by
  dsimp only [θ]
  split
  · exact ⟨zero_lt_one,le_rfl⟩
  next hn =>
    obtain ⟨hy,he⟩ := calm_time a hJ (Bool.eq_false_iff.mpr hn)
    have ht := (show g.publicTime P h (finalMask g P F T J) ≤
        2*age g P F T J-g.publicTime P h (finalMask g P F T J) by linarith only [he])
    exact ⟨div_pos hy (hy.trans_le ht),(div_le_one (hy.trans_le ht)).mpr ht⟩

theorem adjust_on (hp : Pricing.priority g P h (finalMask g P F T J)=true) :
    B.adjust J=(B.phase J).c := by simp [adjust,θ,hp]
theorem adjust_off (hp : ¬chosenLast g P F h T J) :
    B.adjust J=0 ∧ B.denomination J=0 := by
  simp [adjust,denomination,B.no_last hp,Price.idle]

theorem credit_time (hJ : chosenLast g P F h T J) :
    B.denomination J*g.publicTime P h (finalMask g P F T J)=B.adjust J*(2*age g P F T J) := by
  let H := finalMask g P F T J
  have hl := last_posted a.clock (qualified a.clock hJ).1
  by_cases hp : Pricing.priority g P h H=true
  · have hx := Pricing.exposure_time hl hp
    rw [same_lifetime a hJ] at hx
    rw [denomination,B.adjust_on hp]
    linarith only [congrArg (fun t => (B.phase J).c*t) hx]
  obtain ⟨hy,he⟩ := calm_time a hJ (Bool.eq_false_iff.mpr hp)
  have hd : 0 < 2*age g P F T J-g.publicTime P h H := by unfold H;linarith only [hy,he]
  have hf := (Pricing.exposure_fraction a.history hl).2.2 (Bool.eq_false_iff.mpr hp)
  rw [denomination,hf,adjust,θ]
  unfold H at hp
  rw [ite_eq_right hp]
  unfold H at hd
  field_simp
  ring

theorem adjustment (J) :
    -Price.a ≤ 2*B.adjust J ∧ B.adjust J ≤ (B.phase J).positive ∧
      10*(B.phase J).U ≤ Price.a+B.adjust J ∧
      6*(B.phase J).U ≤ Price.a-B.adjust J ∧
      8*(B.phase J).U ≤ Price.a+2*B.adjust J := by
  have h₀ := B.timing J
  by_cases he : chosenLast g P F h T J
  · by_cases hv : Pricing.priority g P h (finalMask g P F T J)=true
    · rw [B.adjust_on hv]
      exact ⟨h₀.lo,h₀.upper,h₀.a1,h₀.a2,h₀.a3⟩
    have hx := (B.ordinary_last he (Bool.eq_false_iff.mpr hv)).2.1
    obtain ⟨h₁,h₂⟩ := theta_range a he
    have hu : B.adjust J ≤ (B.phase J).c := mul_le_of_le_one_right hx h₂
    have h₃ : 0 ≤ B.adjust J := mul_nonneg hx h₁.le
    have h₄ : (B.phase J).U=0 := le_antisymm (le_of_not_gt (fun h => hv
      (B.upgrades (Or.inr h)).1.2.1)) h₀.U
    rw [h₄]
    have hk := hu.trans h₀.hi
    exact ⟨by linarith only [Price.g0,h₃],hu.trans h₀.upper,by linarith only [Price.g0,h₃],
      by linarith only [hk,Price.gK,Price.c0],by linarith only [Price.g0,h₃]⟩
  rw [(B.adjust_off he).1,B.no_last he]
  norm_num [Price.idle,Price.a,activityRate]

end Brief
end
end R67.Era.Season.Scene
