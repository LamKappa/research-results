import Candidate.PathFamily
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable {a b l : List V}

variable {hi : List V} {F : Family V}


def revertLinks (vs : List V) (w : Edge V → Rat) (g : Graph V) :=
  g.flatMap fun e => moves e.1 (links vs w e.1 e.2)

theorem links_bill (vs : List V) (w : Edge V → Rat) (g : Graph V) :
    sumOn (revertLinks vs w g) w=sumOn g (spanCost vs w) := sum_flat ..

theorem realizable_links (w : Edge V → Rat) (loc : Local hi g) (sub : hi ⊆ vs) :
    Local vs (revertLinks vs w g) := by
  intro e m;obtain ⟨p,n,a⟩ := List.mem_flatMap.mp m
  exact moves_local (sub (loc _ n).1) (travel w p.1 (sub (loc _ n).2)).1 e a

theorem connect_links (w : Edge V → Rat) (loc : Local hi g) (sub : hi ⊆ vs)
    (paths : Delivers g late targets) : Delivers (revertLinks vs w g) late targets := by
  intro x m f s c
  apply paths _ m f s
  intro e hit a
  have p := travel w e.1 (sub (loc _ hit).2)
  rw [←p.2.1]
  exact (path_law (fun j k => c j (List.mem_flatMap.mpr ⟨e,hit,k⟩)) a).1

variable [DecidableEq V]

def layer (vs roots : List V) (o : V) (w : Edge V → Rat) :=
  let p := compute vs roots o w
  liftBack vs roots roots p.2 (freeArcs vs p.1)

theorem optimal_layer (incl : roots ⊆ vs) (root : o ∈ roots) (cost : Nonnegative vs w) :
    let y := layer vs roots o w
    Local vs y ∧ Delivers y roots vs ∧
    sumOn y w=spent (compute vs roots o w).2 ∧
    ∀ g, Local vs g → Delivers g roots vs → sumOn y w ≤ sumOn g w := by
  let p := compute vs roots o w
  let G := layer vs roots o w
  obtain ⟨state,delivers⟩ := computed incl root cost
  obtain ⟨local0,q,r,_⟩ := state.refund roots (freeArcs vs p.1) (fun _ k => k) (free_local _ _)
  have cover : Delivers G roots vs := fun _ m => r _ (delivers _ m)
  have low (g : Graph V) (local1 : Local vs g) (ok : Delivers g roots vs) :
      spent p.2 ≤ sumOn g w := by
    have v : 0 ≤ sumOn g p.1 := nn_sum (fun e m => state.sign _ (local1 e m))
    have k : sumOn g p.1+spent p.2 ≤ sumOn g w := state.paid g ok
    grind
  have s : sumOn G w ≤ spent p.2 := by
    rw [free_cost,Rat.zero_add] at q;exact q
  exact ⟨local0,cover,Rat.le_antisymm s (low _ local0 cover),fun g l v => Rat.le_trans s (low g l v)⟩

end OnlineRTSP.Branch
