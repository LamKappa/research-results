import RP.SF167.Brief
import RP.SF167.ShapeRules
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

open Price (Permits Role Timing)

def realUse (a : Scene g P F h Y T) (i : Mask D) :=
  decide (Pricing.priority g P h i=false ∨ a.edgeLabel i)
def rule (B : Brief a cfg A) (i : Mask D) :=
  Price.role (B.kind i) (B.base i) (B.state i) (realUse a i)
def assigned (B : Brief a cfg A) (i : Mask D) :=
  if i ∈ B.menu.enabled then
    (B.price i).arrange (B.kind i) (B.base i) (B.state i) (realUse a i)
  else Price.zero
def phase (B : Brief a cfg A) (J : Finset V) :=
  if chosenLast g P F h T J then B.assigned (finalMask g P F T J) else Price.idle
def exposure (B : Brief a cfg A) (J : Finset V) := (B.phase J).x+(B.phase J).y
def baseTime (B : Brief a cfg A) (J : Finset V) := Price.omega₀-B.exposure J
def biasTime (B : Brief a cfg A) (J : Finset V) := (B.phase J).y-(B.phase J).z


theorem permitted (i : Mask D) : Permits (B.rule i) (B.assigned i) := by
  unfold assigned
  split
  · exact Price.blend_ok _ _
  exact Price.zero_ok _

theorem ordinary : B.rule i=.ordinary ↔ Pricing.priority g P h i=false := by
  rw [rule,Price.role_primary,B.pref]

theorem can_issue (hr : B.rule i=.extra) :
    Pricing.priority g P h i=true ∧ B.sent i ∧ a.edgeLabel i := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := Price.role_upgrade hr
  rw [B.pref] at h₀
  exact ⟨h₀,⟨(B.isA i).mp h₁,h₂⟩,(of_decide_eq_true h₃).resolve_left
    (fun h => by rw [h] at h₀;contradiction)⟩

theorem last_price (hi : i ∈ B.menu.enabled) :
    Price.lastPay (B.s i) (Pricing.fraction g P h i) (B.v i)
      ((B.base i).bonus (B.state i)) (realUse a i) (B.assigned i) := by
  rw [assigned,ite_eq_left hi]
  apply (B.price_ok (B.law.listed hi)).last_ok ((B.present i).mpr hi)
  rw [Price.required,B.pref]
  by_cases hp : Pricing.priority g P h i=true
  · simp [hp]
  rw [show realUse a i=true from decide_eq_true (Or.inl (Bool.eq_false_iff.mpr hp))]
  rfl

theorem timing (J : Finset V) : Timing (B.phase J) := by
  unfold phase
  split
  · exact Price.from_menu (B.permitted _)
  exact Price.idle_ok

theorem no_last (hh : ¬ chosenLast g P F h T J) : B.phase J=Price.idle := ite_eq_right hh

theorem ordinary_last (hc : chosenLast g P F h T J)
    (hn : Pricing.priority g P h (finalMask g P F T J)=false) :
    Permits .ordinary (B.phase J) ∧ 0≤(B.phase J).c ∧ (B.phase J).y=0 := by
  rw [phase,ite_eq_left hc]
  have hp := B.permitted (finalMask g P F T J)
  rw [B.ordinary.mpr hn] at hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hx,_⟩ := hp.shape
  exact ⟨hp,hx rfl⟩

theorem shrink_ok (hy : 0 < (B.phase J).y) :
    chosenLast g P F h T J ∧ Pricing.priority g P h (finalMask g P F T J)=true := by
  by_cases hc : chosenLast g P F h T J
  · exact ⟨hc,Classical.byContradiction (fun h => hy.ne' (B.ordinary_last hc (Bool.eq_false_iff.mpr h)).2.2)⟩
  rw [B.no_last hc] at hy
  exact (lt_irrefl _ hy).elim

theorem upgrades (hz : 0 < (B.phase J).z ∨ 0 < (B.phase J).U) :
    a.markedTree J ∧ B.sent (finalMask g P F T J) := by
  by_cases hc : chosenLast g P F h T J
  · rw [phase,ite_eq_left hc] at hz
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hx⟩ := (B.permitted (finalMask g P F T J)).shape
    have he : B.rule (finalMask g P F T J)=.extra := by
      by_contra hn
      obtain ⟨h₁,h₂⟩ := hx hn
      rw [h₁,h₂] at hz
      simp at hz
    obtain ⟨h₁,h₂,h₃⟩ := B.can_issue he
    exact ⟨⟨hc,h₁,h₃⟩,h₂⟩
  rw [B.no_last hc] at hz
  simp [Price.idle] at hz
end Brief
end
end R67.Era.Season.Scene
