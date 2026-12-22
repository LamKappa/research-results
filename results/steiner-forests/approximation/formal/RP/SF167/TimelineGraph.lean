import RP.SF167.Guard
namespace R67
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

namespace Tracks
open Clusters
variable {d' : D} {v v' z₀ : V} {w₀ : Finset V} {p₀ : Bool → V}

variable {p : Tour V} {n : ℕ} {b₁ b₂ b₃ : Bool} {L : Finset V}
variable (hc : ActualClock g P F h Y T) (hp : traces g P F T p) (hn : n ≤ 3)


def book (a : Guard g P F T n) : Diary (Finset V) where
  age := age g P F T
  nonneg := age_nn g P F T
  tie := a.tie
  hit := raw g P F T p n
  seen := carry g P F T p n
  mark := a.mark
  apart := fun _ _ _ _ _ h => h.1
  flip := fun _ _ _ _ _ h => flip h
  openAt := fun _ _ _ _ _ h => open_at hc h
  retain := fun _ _ _ _ _ h _ hr he => retains hc h hr he.le
  hold := fun _ _ _ _ _ _ hs h _ hr he => h _ hr (hs.trans_lt he)
  join := fun _ _ _ _ _ _ _ _ h h₁ h₂ => through hp h h₁ h₂
  coincide := by
    intro s t J i K j L k hs ht h₁ h₂
    refine together_at (b₂:=j) hc hp hn h₂ ht h₁.1 ?_
    intro r hr he
    exact (retains hc h₁ hr (hs.trans_eq he.symm)).2
  compete := by
    intro s t J i K j L k hs ht h₁ h₂ h₃
    refine together_at (b₂:=j) hc hp hn h₂ ht h₃ ?_
    intro r hr he
    exact (h₁ r hr (hs.trans_eq he.symm)).2
  due := a.due
  unique := a.unique
  prior := by
    intro s t J i K j L hs ht h₁ hm
    exact guard_at (b₁:=i) (b₂:=j) hc hp hn a ht h₁.1 hm
      (fun _ hr he => retains hc h₁ hr (hs.trans_eq he.symm))
  track := by
    intro s t J i K j L hs ht h₁ h₂ hm
    exact guard_at (b₁:=i) (b₂:=j) hc hp hn a ht h₂ hm
      (fun _ hr he => h₁ _ hr (hs.trans_eq he.symm))
  after := fun _ _ _ _ _ _ _ hs hm h => guard_after hp hn a hs hm h

def contact (p : Tour V) (a : Guard g P F T n) (J J' : Finset V) :=
  (∃ t,Diary.Meets (raw g P F T p n t) J J') ∨
  (∃ t,a.mark t J J') ∨ ∃ t,a.mark t J' J

include hc hp hn in
theorem sparse (a : Guard g P F T n) : Thin univ (contact p a) :=
  (book hc hp hn a).thin _

theorem actual (p : Tour V) (a : Guard g P F T n)
    (hr : r ∈ T) (hu : U ∈ g.active r.old) (he : owners g P F (word g U)={J,J'})
    (hne : J≠J') (h₁ : atMost g P F r J n) (h₂ : atMost g P F r J' n)
    (h₃ : strikes g r U (p J)) (h₄ : strikes g r U (p J')) :
    contact p a J J' := by
  obtain ⟨b,hb⟩ := h₃
  obtain ⟨c,hc⟩ := h₄
  exact .inl ⟨r.finish,b,c,hne,r,hr,rfl,h₁,h₂,U,hu,he,hb,hc⟩
end Tracks
end Season
end Era
end
end R67
