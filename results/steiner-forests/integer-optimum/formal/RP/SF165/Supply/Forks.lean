import RP.SF165.Supply.Stem

/-! The marked forest has at most twice as many exceptions as marks.
A block free of exceptions has even crossing count in that forest. -/
namespace R65.Supply.Activation
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Net (tag)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
    {g : Net V E D} {F K T A B : Finset E} {w : E → ℕ}
    {e e₁ e₂ : E} {x y z : V} {U W X S : Finset V} {l : V → Bit}

def forks (g : Net V E D) (T : Finset E) :=
  (g.vertices T).filter fun v => 3 ≤ (g.incidenceAt T v).card

def stops (g : Net V E D) (T : Finset E) (X : Finset V) := X ∪ forks g T

namespace Stem
variable (h : Stem g F T X)
include h

omit [Fintype V] in
theorem incidence (x : V) (hx : x ∈ g.vertices T) :
    2 + (if 3 ≤ (g.incidenceAt T x).card then 1 else 0) ≤
      (g.incidenceAt T x).card + (if x ∈ X then 1 else 0) := by
  obtain ⟨e,he,hs⟩ := g.mem_vertices.mp hx
  have hp : 0 < (g.incidenceAt T x).card := card_pos.mpr
    ⟨e,mem_filter.mpr ⟨he,hs⟩⟩
  by_cases hm : x ∈ X
  · split_ifs <;> omega
  have := g.lonely h.forest h.used hx hm
  split_ifs <;> omega

theorem fork_bound : (forks g T).card ≤ X.card := by
  have hx := sum_le_sum h.incidence
  have h₁ (e) (he : e ∈ T) : g.incidenceCount (g.vertices T) e=2 := by
    obtain ⟨h₁,h₂⟩ := g.vertices_pair he
    simp [R67.Net.incidenceCount,h₁,h₂]
  have h₂ : ((g.vertices T).filter fun x => x ∈ X).card ≤ X.card :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  rw [sum_add_distrib,sum_add_distrib,g.incidence_sum_ends h.forest,
    sum_congr rfl h₁,←sum_filter,←sum_filter,sum_const,sum_const,
    sum_const,sum_const] at hx
  simp only [smul_eq_mul,mul_one] at hx
  unfold forks
  have he := g.forest_size h.forest
  omega

theorem stop_bound : (stops g T X).card ≤ 2*X.card :=
  (card_union_le ..).trans ((Nat.add_le_add_left h.fork_bound X.card).trans_eq (two_mul _).symm)

omit [Fintype V] in
theorem internal (hn : Disjoint U (stops g T X)) (x : V) (hx : x ∈ U) :
    (g.incidenceAt T x).card = if x ∈ g.vertices T then 2 else 0 := by
  have hi := disjoint_left.mp hn hx
  split
  next hp =>
    have h₁ := g.lonely h.forest h.used hp (fun h => hi (mem_union_left _ h))
    have h₂ : ¬3≤(g.incidenceAt T x).card :=
      fun h => hi (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩))
    omega
  next hp =>
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun i ht =>
      hp (g.mem_vertices.mpr ⟨i,mem_filter.mp ht⟩)

omit [Fintype V] in
theorem even (hn : Disjoint U (stops g T X)) :
    g.width T (tag U)%2=0 := by
  let inside (e : E) := (g.ends e).1 ∈ U ∧ (g.ends e).2 ∈ U
  have hh (e : E) : g.incidenceCount U e =
      (if g.jump (tag U) e≠0 then 1 else 0)+(if inside e then 2 else 0) := by
    by_cases a : (g.ends e).1 ∈ U <;> by_cases b : (g.ends e).2 ∈ U <;>
      simp [R67.Net.incidenceCount,R67.Net.jump,tag,inside,a,b]
  have he := g.incidence_sum_ends h.forest U
  rw [sum_congr rfl (h.internal hn),sum_congr rfl (fun e _ => hh e),
    sum_add_distrib,←sum_filter,←sum_filter,←sum_filter,sum_const,sum_const,sum_const] at he
  simp only [smul_eq_mul,mul_one] at he
  unfold R67.Net.width R67.Net.crossingSet
  omega

end Stem
end
end R65.Supply.Activation
