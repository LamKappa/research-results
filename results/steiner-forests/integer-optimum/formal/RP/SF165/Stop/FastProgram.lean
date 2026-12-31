import RP.SF165.Stop.FastDriver
import RP.SF165.Stop.Program

/-! The stopping code is uniform in the two resource readings.
The fixed search width and the number of stages do not depend on the
instance. In particular no witness in the price comparison is needed. -/

namespace R65.Stop.Fast
noncomputable section
open QCode Finset R67 R67.Net Tempo.Joint
open scoped Classical
variable {I J : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word} {y : J → Tempo.Word} {j : J → I}
  {V E D : I → Type}
  [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
  [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
  [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)]
  {g : ∀ i,Net (V i) (E i) (D i)} {P N F : ∀ i,Finset (E i)}
  {S U L : ∀ i,Finset (V i)} {p q : ∀ i,V i → ℚ}
  {a b c : I → ℚ} {u v : ∀ i,V i}

variable {h : ∀ i,History (E i)} {rank : ∀ i,V i → ℕ}
    (hh : Tempo.Joint.Public m x g P h)
include hh

theorem graph :
    Given m x (fun i => weighted (g i) (P i) (h i)) := by
  have hu := hh.graph.overlay
  refine ⟨hu.points,hu.edges,hu.names,hu.ends,hu.ask,?_,hu.codeV,hu.codeE⟩
  intro J j y r e he
  exact ((hh.via r).physical he).add
    ((Ready.fixed _ _ (0:ℚ)).ratMax ((hh.via r).virtual he))

theorem input (hp : Ready m x p) (hr : Ready m x rank) :
    InHand m x (fun i => problem (g i) (P i) (h i) (p i) (rank i)) :=
  ⟨graph hh,hh.trials hp,hh.graph.points.keep _ (fun r _ hv _ => (Ready.fixed _ _ (0:ℚ)).ratLt
    ((hh.graph.points.via r).readTable (hp.via r) hv)),hp,hr⟩

theorem program (hp : Ready m x p) (hr : Ready m x rank) (k : ℕ) :
    Ready m x (fun i => stop (g i) (P i) (h i) (p i) (rank i) k) := by
  have hd := input hh hp hr
  have hc : CanCall m x (fun i => cost (g i) (P i) (h i)) :=
    fun ⦃_ _ _⦄ r _ hz => (hh.graph.via r).bill ((hh.via r).deliver hz)
  exact hh.deliver (hd.best hd.start k 0 Cfg.N hc)

end
end R65.Stop.Fast
