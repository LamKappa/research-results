import RP.SF165.Stop.ApplyGate
import RP.SF165.Stop.LastSlice
import RP.SF165.Stop.Cards

/-! Whole-tree authorization in the final time slice. No early recut
is invoked in this argument. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v r : V} {p q d : V → ℚ} {w : E → ℚ} {a b t : ℚ}

namespace Body
open Cut Cut.Scan
variable {c : Scan V E} {f : Preference V} {n : ℕ}

variable {j : V} {Y₀ : Type} {A₀ : Flow V Y₀}

variable {u : V} {m : Shop V} {z : Y₀}

def cap (c : Scan V E) (j u : V) :=
  max (peak c.p (c.tails j)) (c.p u)

def ceiling (c : Scan V E) (j u : V) (M : Finset V) :=
  if j ∈ M then c.p j else cap c j u

def lowerTo (c : Scan V E) (j u : V) (M : Finset V) (v : V) :=
  if c.root ∈ M then c.p v else min (c.p v) (ceiling c j u M)

structure Favor (g : Net V E D) (N : Finset E) (c : Scan V E) (f : Preference V)
    (m : Shop V) (j u : V) (M : Finset V) : Prop where
  act : Actual g N m.prize c
  shop : m.Ok
  sorted : f.ordered c.p c.names
  high : f.best c.names c.root
  second : f.best (c.names.erase c.root) j
  top : c.root ∈ c.support
  next : j ∈ c.support.erase c.root
  witness : u ∈ c.support.erase c.root
  active : m.allow = true
  auth : m.priority c.root ≤ m.priority u
  aux : c.p u < c.p j → m.priority j ≤ m.priority u
  grant : c.p j ≤ c.q u
  origin : u ∈ m.origin
  fresh : ∀ x ∈ c.support, x ∉ M → x ∈ m.fresh

namespace Favor
variable (h : Favor g N c f m j u M)
include h

theorem second_bound (hx : x ∈ c.support.erase c.root) : c.p x ≤ c.p j := by
  have hu : x ∈ c.names.erase c.root := mem_erase.mpr
    ⟨(mem_erase.mp hx).1,(mem_filter.mp (mem_erase.mp hx).2).1⟩
  exact h.sorted _ (mem_erase.mp hu).2 _ (mem_erase.mp h.second.1).2 (h.second.2 _ hu)

theorem cap_le : cap c j u ≤ c.p j := by
  have hs := h.next
  exact max_le (peak_le (mem_filter.mp (mem_erase.mp hs).2).2.le
    (fun _ hv => h.second_bound (mem_erase.mp hv).2)) (h.second_bound h.witness)

theorem prices :
    0 ≤ ceiling c j u M ∧ c.p u ≤ ceiling c j u M ∧ ceiling c j u M ≤ c.p j := by
  have hh := (mem_filter.mp (mem_erase.mp h.witness).2).2.le
  unfold ceiling
  split
  · exact ⟨hh.trans (h.second_bound h.witness),h.second_bound h.witness,le_rfl⟩
  exact ⟨hh.trans (le_max_right _ _),le_max_right _ _,h.cap_le⟩

theorem kept (hx : x ∈ c.support) (hm : x ∈ M) :
    lowerTo c j u M x = m.prize x := by
  rw [lowerTo,← h.act.price]
  split
  · rfl
  next hr =>
    apply min_eq_left
    have he : x ≠ c.root := fun he => hr (he ▸ hm)
    by_cases hj : j ∈ M
    · rw [ceiling,ite_eq_left hj]
      exact h.second_bound (mem_erase.mpr ⟨he,hx⟩)
    rw [ceiling,ite_eq_right hj,cap]
    have ht : x ∈ c.tails j := tail_iff.mpr ⟨fun e => hj (e ▸ hm),he,hx⟩
    exact (le_peak _ ht).trans (le_max_left _ _)

theorem witnesses :
    ∀ v ∈ ({c.root,j,u} : Finset V), v ∈ c.names ∧ c.p j ≤ c.q v := by
  intro v hv
  have hj := (mem_erase.mp h.second.1).2
  have hr := h.act.sound.head
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with he|he|he
  · rw [he]
    exact ⟨hr,(h.sorted _ hj _ hr (h.high.2 _ hj)).trans (h.act.sound.prize _ hr).2.1⟩
  · rw [he]
    exact ⟨hj,(h.act.sound.prize _ hj).2.1⟩
  rw [he]
  exact ⟨(mem_filter.mp (mem_erase.mp h.witness).2).1,h.grant⟩

theorem grantor (hx : x ∈ c.support) (he : lowerTo c j u M x < m.prize x) :
    x ∈ ({c.root,j,u} : Finset V) ∧ m.allow = true ∧ x ∈ m.fresh ∧
    ∃ v ∈ m.origin, m.priority x ≤ m.priority v ∧ m.prize v ≤ lowerTo c j u M x ∧
      v ∈ ({c.root,j,u} : Finset V) ∧ g.walk c.edges x v := by
  have hnew : x ∉ M := fun hm => he.ne (h.kept hx hm)
  rw [← h.act.price,lowerTo] at he
  split at he
  · exact (lt_irrefl _ he).elim
  next hr =>
    have hlt : ceiling c j u M < c.p x := lt_of_not_ge (fun h' =>
      he.ne (min_eq_left h'))
    have hpair : x = c.root ∨ x = j := by
      by_cases hx₁ : x = c.root
      · exact .inl hx₁
      right
      by_contra hx₂
      have ht : x ∈ c.tails j := tail_iff.mpr ⟨hx₂,hx₁,hx⟩
      unfold ceiling at hlt
      split at hlt
      · exact hlt.not_ge (h.second_bound (mem_erase.mpr ⟨hx₁,hx⟩))
      exact hlt.not_ge ((le_peak _ ht).trans (le_max_left _ _))
    refine ⟨by simp only [mem_insert,mem_singleton];tauto,h.active,h.fresh x hx hnew,u,h.origin,?_,?_,by simp,
      h.act.tree _ (mem_filter.mp hx).1 _ (mem_filter.mp (mem_erase.mp h.witness).2).1⟩
    · rcases hpair with h'|h'
      · rw [h'];exact h.auth
      rw [h'] at hlt ⊢
      exact h.aux (h.prices.2.1.trans_lt hlt)
    rw [lowerTo,ite_eq_right hr,min_eq_right hlt.le,← h.act.price]
    exact h.prices.2.1

end Favor

end Body

end
end R65.Stop
