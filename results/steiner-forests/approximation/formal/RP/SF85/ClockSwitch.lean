import RP.SF85.SlimRate
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)


def selected (J : Finset V) :=
  kept g P F T J ∧ ever g P F T J 2 ∧ finalMask g P F T J ∈ v.menu.enabled ∧
    v.dial.choice (finalMask g P F T J) = none
def anchor (J : Finset V) :=
  let A := (a.pivot J).filter fun d => finalMask g P F T J d ≠ 0
  if h : A.Nonempty then h.choose else v.menu.packet 0 center

theorem anchor_true (hs : v.selected J) :
    v.anchor J ∈ a.pivot J ∧ finalMask g P F T J (v.anchor J)≠0 := by
  obtain ⟨d,hd,he⟩ := a.found (a.root_final hs.2.1) (a.final_owner hs.2.1)
  let R := (a.pivot J).filter fun d => finalMask g P F T J d ≠ 0
  have h₀ : R.Nonempty := ⟨_,mem_filter.mpr ⟨hd,he⟩⟩
  rw [show v.anchor J=h₀.choose from dite_eq_left h₀]
  exact mem_filter.mp h₀.choose_spec

def rule : Policy g P F T := ⟨v.selected,v.anchor,fun _ h => (v.anchor_true h).2⟩
theorem only_anchors : narrows a v.rule := fun _ hs => (v.anchor_true hs).1

theorem premium (hs : v.selected J) :
    let i := finalMask g P F T J
    1 < g.x P h i ∧ v.charged i=0 ∧
    k ≤ s₀ i-p+(R85.J-s₀ i)*v.part i ∧ k ≤ W+(1-v.part i)*s₀ i+Rates.ω*p := by
  intro i
  have hi := a.visible (a.root_final hs.2.1)
  have h₀ := (v.earns hi hs.2.2.1).2.2
  rw [hs.2.2.2,Rates.Window.clock] at h₀
  exact ⟨of_decide_eq_true h₀.1,(v.sound.matches hi).1.symm.trans h₀.2.1,h₀.2.2⟩

theorem solitary (hs : v.selected J) (hi : i ∈ g.labels P h)
    (hp : 1 < g.x P h i) (hne : i≠finalMask g P F T J) :
    i (v.anchor J)=0 := by
  by_contra hx
  exact hne (Net.exclusive a.history hi (a.visible (a.root_final hs.2.1)) hp
    (v.premium hs).1 hx (v.anchor_true hs).2)

def program (J : Finset V) := (v.dial.choice (finalMask g P F T J)).getD Plan.left

theorem standard (h₀ : kept g P F T J) (he : ever g P F T J 2) (hs : ¬v.selected J) :
    let i := finalMask g P F T J
    let t := v.program J
    k-offset g P h i*t.c+4*t.a*v.charged i-t.b*v.debit i ≤ v.normalCash i := by
  intro i t
  have hi := a.visible (a.root_final he)
  unfold normalCash
  split
  next hv =>
    have hn : v.dial.choice i ≠ none := fun h => hs ⟨h₀,he,hv,h⟩
    have hh : v.dial.choice i = some t := by
      change v.dial.choice i=some ((v.dial.choice i).getD Plan.left)
      cases ha : v.dial.choice i
      · exact (hn ha).elim
      · rfl
    have hc := (v.earns hi hv).2.2
    change (v.dial.price i).clock _ _ (v.dial.choice i) at hc
    rw [hh,Rates.Window.clock] at hc
    obtain ⟨hx,_,hy,_⟩ := v.sound.matches (show i ∈ g.labels P h from hi)
    rw [hx,hy] at hc
    exact hc
  have hc := mul_nonneg (offset_ok a hi).1 (Rates.cpos t)
  have hd := mul_nonneg (Rates.bpos t) (v.debit_ok hi).1
  have he : 4*t.a*v.charged i ≤ 1/2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (v.external_ok i).2
      (mul_nonneg (by norm_num) (Rates.apos t)))
    cases t <;> decide +kernel
  linarith only [hc,hd,he,show k≤1/2 by decide +kernel]

end Board
end Scene
end Season
end Era
end
end R85
