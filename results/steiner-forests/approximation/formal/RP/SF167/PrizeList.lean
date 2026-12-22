import RP.SF167.PrizeOpt
namespace R67.ForestDP
open Finset
variable {V E D R : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) {w : Leaf V E} {es : List E}
    {g : Net V E D} {A : Finset V} {a : Input V E R}

open Net.Anchored
variable [Fintype V] {vs anchors offer : List V} {p : V → ℚ} {x r : V} {z : V → V}
open Net.Collection
variable {q : V → ℚ} {c : E → ℚ} {b : V}


def findTree [AddCommMonoid R] [LinearOrder R] [One R] (vs : List V) (es : List E)
    (b : V) (w : E → R) (r : V → R) :=
  chooseKeep ends es
    (keyedSolve (built ends vs es [b] w r) (schedule ends es.length es) (unpaid b r))

theorem objective_eq (hvs : ∀ v, v ∈ vs) (hn : vs.Nodup) (b : V) (z : V → V) :
    energy (built g.ends vs es [b] g.cost p) univ es.toFinset (unpaid b p) z =
      cost g es.toFinset b p z := by
  unfold cost energy
  refine congrArg (_+·) (sum_congr rfl ?_)
  intro i hi
  exact pair_eq (anchors:=[b]) hvs hn hi _ _

theorem found (hvs : ∀ v, v ∈ vs) (hn : vs.Nodup) (hf : g.forest es.toFinset)
    (b : V) (hp : ∀ v, 0 ≤ p v) :
    Best g es.toFinset b p (findTree g.ends vs es b g.cost p).toFinset := by
  have h0 : (built g.ends vs es [b] g.cost p).ends = g.ends := rfl
  have ht := solve_correct (leaves_valid hvs) (scheduled h0 es.length
    (List.toFinset_card_le es) hf (subset_univ _)) (unpaid b p)
  rw [findTree,kept_set,keyed_eq _ (leaves_valid (g:=g) hvs)]
  apply optimal_solution g hf hp
  have hx := feasible_eq (g:=g) (es:=es) (anchors:=[b]) (p:=p) (z:=_) hvs |>.mp ht.1
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq] at hx
  refine ⟨hx,?_⟩
  intro z hz
  have hx' := feasible_eq (g:=g) (es:=es) (anchors:=[b]) (p:=p) (z:=z) hvs
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq] at hx'
  have h1 := ht.2 z (hx'.mpr hz)
  rw [objective_eq hvs hn,objective_eq hvs hn] at h1
  exact h1

end R67.ForestDP
