import RP.SF85.Modes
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

namespace Board
variable (u₀ : Board a cfg s₀ τ)
def rootsOnly : Supply a cfg s₀ τ where
  menu := u₀.menu
  law := u₀.law
  duration := u₀.duration
  close := u₀.close
  eligible := ∅
  sub := empty_subset _
  price := fun _ => 0
  offset := fun _ => 0
  limit := fun _ _ => ⟨le_rfl,J_pos.le⟩
  positive := fun _ _ => le_rfl
  income := by simp
  posted := u₀.stopped.1

theorem paid_price (hi : i ∈ u₀.dial.active) :
    u₀.dial.reserve i*g.publicTime P h i+
    (∑ j ∈ g.labels P h,(if j≠i ∧ ∃ k : Width,j (u₀.menu.packet i k) ≠ 0 then
      u₀.charged j else 0)*g.publicTime P h j)=s₀ i*g.publicTime P h i := by
  have he :
      (g.labels P h).filter (fun j => j≠i ∧ ∃ k : Width,j (u₀.menu.packet i k) ≠ 0) =
      u₀.dial.touched i := by
    ext j
    rw [mem_filter]
    unfold dial viewed
    rw [Rates.NamedPool.touches]
    simp only [Pouch.items,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨hj,ne,k,hk⟩
      exact ⟨hj,ne,_,⟨k,rfl⟩,hk⟩
    rintro ⟨hj,ne,d,⟨k,rfl⟩,hk⟩
    exact ⟨hj,ne,k,hk⟩
  simp only [ite_mul,zero_mul,← sum_filter,he]
  exact u₀.sound.cost_identity hi

def long : Supply a cfg s₀ τ where
  menu := u₀.menu
  law := u₀.law
  duration := u₀.duration
  close := u₀.close
  eligible := u₀.dial.active
  sub := u₀.dial.active_sub
  price := u₀.dial.reserve
  offset := u₀.charged
  limit := fun i hi =>
    ⟨(u₀.sound.reserve_bound hi).1, (u₀.sound.reserve_bound hi).2.trans (u₀.prices i hi).2⟩
  positive := fun i _ => (u₀.dial.ext_bounds i).1
  income := fun _ hi => (u₀.paid_price hi).le
  posted := u₀.stopped.1

def qualified := (g.labels P h).filter (fun i => 0 < (u₀.result i).l)

theorem qualified_at (hi : i ∈ u₀.qualified) :
    i ∈ u₀.menu.enabled ∧ 1 < g.x P h i ∧ 0 < u₀.money i :=
  u₀.invited (mem_filter.mp hi).1 (mem_filter.mp hi).2

theorem head_price (hi : i ∈ u₀.qualified) :
    u₀.money i*g.publicTime P h i+
    (∑ j ∈ g.labels P h,(if j≠i ∧ ∃ k : Width,
      j ((u₀.menu.primary g P h).packet i k) ≠ 0 then p else 0)*g.publicTime P h j)
    ≤ s₀ i*g.publicTime P h i := by
  let d := u₀.menu.packet i center
  have he :
      (g.labels P h).filter (fun j => j≠i ∧ ∃ k : Width,
        j ((u₀.menu.primary g P h).packet i k) ≠ 0)=(g.mentions P h d).erase i := by
    ext j
    simp only [Net.mentions,mem_filter,mem_erase]
    constructor
    · rintro ⟨hj,ne,k,hk⟩
      exact ⟨ne,hj,hk⟩
    rintro ⟨ne,hj,hk⟩
    exact ⟨hj,ne,center,hk⟩
  have hg := u₀.qualified_at hi
  have hx := u₀.law.marks i hg.1 center
  simp only [ite_mul,zero_mul,← sum_filter,he]
  exact Rates.NamedPool.reserve_all (s:=s₀) a.history (mem_filter.mp hi).1 hx hg.2.2

def short (S : Finset (Mask D)) : Supply a cfg s₀ τ where
  menu := u₀.menu.primary g P h
  law := u₀.law.primary a.history
  duration := fun i hi => u₀.duration i (mem_filter.mp hi).1
  close := u₀.close.primary
  eligible := u₀.qualified ∩ S
  sub := fun _ hi => mem_filter.mpr ⟨(u₀.qualified_at (mem_inter.mp hi).1).1,
     (u₀.qualified_at (mem_inter.mp hi).1).2.1⟩
  price := u₀.money
  offset := fun _ => p
  limit := fun _ hi => u₀.limited hi
  positive := fun _ _ => p_pos.le
  income := fun _ hi => u₀.head_price (mem_inter.mp hi).1
  posted := u₀.stopped.2

end Board
end Scene
end Season
end Era
end
end R85
