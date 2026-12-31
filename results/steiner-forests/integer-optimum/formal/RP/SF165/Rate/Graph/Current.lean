import RP.SF165.Rate.Graph.Base
namespace R65.Rate.Graph
open Finset
noncomputable section
open scoped Classical

variable {V E : Type} [DecidableEq V]

def Fits (A : Finset E) (f : E → ℤ) := ∀ e ∈ A, -1 ≤ f e ∧ f e ≤ 1

namespace Ends
def divergence (G : Ends V E) (A : Finset E) (f : E → ℤ) (v : V) :=
  ∑ i ∈ A, ((if G.a i=v then f i else 0)-(if G.b i=v then f i else 0))
def outward (G : Ends V E) (f : E → ℤ) (S : Finset V) (e : E) :=
  (if G.a e ∈ S then f e else 0)-(if G.b e ∈ S then f e else 0)

def change (f : E → ℤ) (i : E) (z : ℤ) [DecidableEq E] :=
  fun e => f e + if i=e then z else 0

variable (G : Ends V E) {f : E → ℤ} {A : Finset E} {e : E}
theorem div_change [DecidableEq E] (he : e ∈ A) (f : E → ℤ) (z : ℤ) (v : V) :
    G.divergence A (change f e z) v = G.divergence A f v +
      ((if G.a e=v then z else 0)-(if G.b e=v then z else 0)) := by
  unfold divergence
  let d := fun i => (if G.a i=v then z else 0) - (if G.b i=v then z else 0)
  have hs : ∑ i ∈ A, (if e=i then d i else 0) = d e := by rw [sum_ite_eq,ite_eq_left he]
  change _ = _ + d e
  rw [← hs,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : e=i
  · subst i
    unfold change d
    split_ifs <;> omega
  simp [change,h]

theorem div_sum (A : Finset E) (f : E → ℤ) (S : Finset V) :
    ∑ x ∈ S, G.divergence A f x = ∑ e ∈ A,G.outward f S e := by
  unfold divergence outward
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq]

theorem div_zero [Fintype V] (A : Finset E) (f : E → ℤ) :
    ∑ x,G.divergence A f x = 0 := by
  rw [G.div_sum]
  simp [outward]

variable [Fintype E]
theorem div_cut [DecidableEq E] (A : Finset E) (f : E → ℤ) (S : Finset V) :
    ∑ x ∈ S,G.divergence A f x = ∑ e ∈ A ∩ G.cut S,G.outward f S e := by
  rw [G.div_sum]
  symm
  apply sum_subset inter_subset_left
  intro e he hn
  have ht := G.outside.mp fun h => hn (mem_inter.mpr ⟨he,h⟩)
  simp [outward,ht]

omit [Fintype E] in
theorem outward_bounds (hf : Fits A f) (he : e ∈ A) (S : Finset V) :
    -1 ≤ G.outward f S e ∧ G.outward f S e ≤ 1 := by
  have h := hf e he
  unfold outward
  split_ifs <;> omega

theorem saturate [DecidableEq E] (hf : Fits A f) {S : Finset V}
    (h : ∑ x ∈ S,G.divergence A f x = ((A ∩ G.cut S).card:ℤ))
    (he : e ∈ A ∩ G.cut S) : G.outward f S e = 1 := by
  have hh (i) (hi : i ∈ A ∩ G.cut S) := (G.outward_bounds hf (mem_inter.mp hi).1 S).2
  by_contra hn
  have ht := sum_lt_sum hh ⟨e,he,(hh e he).lt_of_ne hn⟩
  rw [← G.div_cut,sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht.ne h
end Ends
end
end R65.Rate.Graph
