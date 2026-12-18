import RP.SF85.ThreeBoards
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

namespace Supply
variable (p₀ : Supply a cfg s₀ τ) (c : Policy g P F T)

def slots (J : Finset V) :=
  p₀.eligible.filter fun i => a.early i J ∧ ∀ d ∈ a.desks c J,i d=0

theorem before (hi : i ∈ p₀.slots c J) :
    i ∈ p₀.eligible ∧ a.early i J ∧ ∀ d ∈ a.desks c J,i d=0 := mem_filter.mp hi

theorem listed (hi : i ∈ p₀.slots c J) : i ∈ g.labels P h :=
  p₀.law.listed (p₀.sub (p₀.before c hi).1)

def ledger : Docket g P F h Y T where
  clock := a.clock
  history := a.history
  minimal := a.minimal
  paths := a.paths
  routing := a.routing
  roots := a.desks c
  fixed := fun _ _ h => a.desk_owner c h
  entries := p₀.slots c
  packet := p₀.menu.packet
  mark := fun _ _ h => p₀.law.marks _ (p₀.sub (mem_filter.mp h).1)
  owner := fun _ _ h _ hd => Docket.alone_here (mem_filter.mp h).2.1.1 hd
  publicRow := fun _ _ h => p₀.listed c h
  limitTime := fun _ _ h => p₀.duration _ (p₀.sub (mem_filter.mp h).1)
  localFee := fun _ _ h => p₀.close _ (p₀.sub (mem_filter.mp h).1)
  rate := p₀.price
  limit := p₀.limit

theorem clearance (b₁ : Board a cfg s₀ τ) :
    (p₀.ledger c).CanUse cfg p₀.menu :=
  ⟨fun J => (a.desk_length c J).trans ((a.high J).trans b₁.cap),
    fun _ _ hi => (mem_filter.mp hi).2.2,
    fun _ _ hi => p₀.sub (mem_filter.mp hi).1,rfl,b₁.real⟩

theorem cover : (p₀.ledger c).Covers p₀.offset s₀ := by
  refine ⟨p₀.positive,?_⟩
  intro J i hi
  have hx := p₀.listed c hi
  have h0 := p₀.income i (mem_filter.mp hi).1
  apply le_trans _ h0
  let x := fun j : Mask D => if j=i then p₀.price i*g.publicTime P h i else 0
  have he : ∑ j ∈ g.labels P h,x j=p₀.price i*g.publicTime P h i := by
    simp [x,hx]
  rw [←he,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  unfold Docket.tariff Docket.collides
  by_cases h : j=i
  · subst j;simp [x,ledger]
  by_cases he' : ∃ k : Width,j (p₀.menu.packet i k) ≠ 0
  · simp [x,h,ledger,he']
  simp [x,h,ledger,he']

def proceeds (r : Era V E) (U : Finset V) := (p₀.ledger c).receipts p₀.offset r U

theorem nonnegative (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    0 ≤ p₀.proceeds c r U := (p₀.cover c).sum_nn hr hu

end Supply
end Scene
end Season
end Era
end
end R85
