import RP.SF85.ThinPaid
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

/-- A public table and a choice of hidden comparison, with no attachment choice yet. -/
structure Board (a : Scene g P F h Y T) (cfg : Setup) (s₀ : Prices D) (τ : ℚ) where
  menu : ListOf D
  law : Law g P h menu
  duration : ∀ i ∈ menu.enabled,g.lastVisit P h i ≤ Sweep.inv*g.publicTime P h i
  close : menu.near g P h Sweep.reach
  cap : threshold rounds ≤ cfg.n
  size : ∀ i ∈ menu.enabled,(menu.packet i).items.card + 1 ≤ tune.steps
  real : cfg.C.lamp.M=Docket.rangePrice
  prices : ∀ i ∈ g.labels P h,0≤s₀ i ∧ s₀ i ≤ R85.J
  fee : 0 ≤ τ
  totalFee : (g.labels P h).card * τ = ε*g.volume h P
  stopped : CoversTable g P h cfg menu (prizes g P h s₀ τ)

namespace Board
variable (b₁ : Board a cfg s₀ τ)
def dial := viewed g P h s₀ b₁.menu
theorem sound : b₁.dial.Sound :=
  Rates.NamedPool.ready a.history b₁.law.listed b₁.prices
def result (i : Mask D) := b₁.dial.answer i
def money (i : Mask D) := b₁.dial.minimum i
def charged (i : Mask D) := b₁.dial.external i

theorem limited (hi : i ∈ g.labels P h) :
    0 ≤ b₁.money i ∧ b₁.money i ≤ R85.J := by
  obtain ⟨h0,h1⟩ := b₁.prices i hi
  have he := (Rates.decay_unit (Net.range_x a.history hi).1 (Net.range_x a.history hi).2).nn
  change 0 ≤ Rates.money (s₀ i) (g.x P h i) ∧ Rates.money (s₀ i) (g.x P h i) ≤ R85.J
  unfold Rates.money
  split
  · exact ⟨le_max_left ..,max_le J_pos.le
      ((sub_le_self _ (mul_nonneg p_pos.le he)).trans h1)⟩
  exact ⟨le_rfl,J_pos.le⟩

theorem quote (hi : i ∈ g.labels P h) :
    0 ≤ (b₁.result i).v ∧ (b₁.result i).v ≤ 1 ∧ 0 ≤ (b₁.result i).l ∧
      (b₁.result i).l ≤ Rates.β ∧ 0 ≤ (b₁.result i).t ∧ (b₁.result i).t ≤ (b₁.result i).v := by
  obtain ⟨ha,hb,hc,hd,he,hf,_⟩ := (b₁.sound.answer hi).1.1
  exact ⟨ha,hb,hc,hd,he,hf⟩

theorem invited (hi : i ∈ g.labels P h) (hl : 0 < (b₁.result i).l) :
    i ∈ b₁.menu.enabled ∧ 1 < g.x P h i ∧ 0 < b₁.money i :=
  b₁.sound.first_only hi hl

def full : Policy g P F T := ⟨fun _ => False,fun _ => b₁.menu.packet 0 center,by simp⟩

theorem not_thin (J : Finset V) : ¬b₁.full.shrink J := fun h => h
theorem all_desks : a.desks b₁.full=a.pivot := by
  funext J
  simp [desks,not_thin]
theorem trained (i : Mask D) : respects (h:=h) b₁.full i := fun _ _ hs => False.elim hs

end Board

/-- A source of optional-claim income, before choosing the hidden subset. -/
structure Supply (a : Scene g P F h Y T) (cfg : Setup) (s₀ : Prices D) (τ : ℚ) where
  menu : ListOf D
  law : Law g P h menu
  duration : ∀ i ∈ menu.enabled,g.lastVisit P h i ≤ Sweep.inv*g.publicTime P h i
  close : menu.near g P h Sweep.reach
  eligible : Finset (Mask D)
  sub : eligible ⊆ menu.enabled
  price : Prices D
  offset : Prices D
  limit : ∀ i ∈ g.labels P h,0 ≤ price i ∧ price i ≤ R85.J
  positive : ∀ i ∈ g.labels P h,0 ≤ offset i
  income : ∀ i ∈ eligible,
    price i*g.publicTime P h i+
    (∑ j ∈ g.labels P h,
      (if j≠i ∧ ∃ k : Width,j (menu.packet i k) ≠ 0 then offset j else 0) * g.publicTime P h j)
        ≤ s₀ i*g.publicTime P h i
  posted : Denied g P h cfg menu (prizes g P h s₀ τ)
end Scene
end Season
end Era
end
end R85
