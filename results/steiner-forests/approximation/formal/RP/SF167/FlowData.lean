import RP.SF167.FlowBound
import RP.SF167.SyncProposal
namespace Tempo.Joint
open QCode Finset R67
open scoped Classical
noncomputable section
variable {I J : Type} {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
open R67.Closure
variable {A : I → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
    [∀ i,QCode (A i)] {u v : ∀ i,A i} {S : ∀ i, Finset (A i)}
    {s : ∀ i,Closure.State (A i)} {a : ∀ i,A i → A i → Prop} {w : ∀ i,A i → ℚ}


theorem Ready.pairSpace (ha : Ready m x fun i => (univ:Finset (A i)))
    {B : I → Type} [∀ i,QCode (B i)] [∀ i,DecidableEq (B i)] [∀ i,Fintype (B i)]
    (hb : Ready m x fun i => (univ:Finset (B i))) :
    Ready m x fun i => (univ : Finset (A i × B i)) :=
  (ha.productSet hb).change fun _ => by ext;simp

theorem Ready.natLt {u v : I → ℕ} (hu : Ready m x u) (hv : Ready m x v) :
    Judge m x fun i => u i<v i :=
  (hv.natLe hu).neg.iff fun _ => not_le

theorem Judge.indicator {p : I → Prop} {q : I → ℚ} (hp : Judge m x p) (hq : Ready m x q) :
    Ready m x fun i => Closure.tag (p i) (q i) :=
  hp.ite hq (Ready.fixed _ _ (0:ℚ))

structure SupportGraph (m : I → Scale) (x : I → Word) (a : ∀ i,A i → A i → Prop) : Prop where
  vertices : Ready m x (fun i => (univ:Finset (A i)))
  query : ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄,Refines m x y j →
    ∀ u v : ∀ t,A (j t),Ready (m ∘ j) y u → Ready (m ∘ j) y v →
    Judge (m ∘ j) y (fun t => a (j t) (u t) (v t))

namespace SupportGraph
variable (G : SupportGraph m x a)
include G
omit [(i : I) → DecidableEq (A i)] in
theorem via (r : Refines m x y j) : SupportGraph (m ∘ j) y (fun i => a (j i)) :=
  ⟨G.vertices.via r,fun ⦃_ _ _⦄ h => G.query (r.comp h)⟩

omit [(i : I) → DecidableEq (A i)] in
theorem links (hu : Ready m x u) (hv : Ready m x v) :
    Judge m x (fun i => a i (u i) (v i)) :=
  G.query (j:=id) (Fast.self ..) u v hu hv

theorem residual (hs : Ready m x s) : SupportGraph m x (fun i => stepTo (a i) (s i)) := by
  refine ⟨G.vertices,?_⟩
  intro J j y r u v hu hv
  have hp := (G.vertices.pairSpace G.vertices).via r
  exact (G.query r _ _ hu hv).or ((hp.readTable (hs.proj2.proj1.via r)
    (hu.zip hv)).ratLt (Ready.fixed _ _ (0:ℚ)))

theorem spread (hS : Ready m x S) :
    Ready m x (fun i => Closure.expand (a i) (S i)) := by
  refine G.vertices.keep _ ?_
  intro J j y r v hv _
  apply (hv.setMem (hS.via r)).or
  exact (hS.via r).anyOf _ (fun ⦃_ _ _⦄ t u hu _ => G.query (r.comp t) u _ hu (hv.via t))

theorem reachable (hs : Ready m x s) :
    Ready m x (fun i => side (a i) (s i)) := by
  have h₀ : Ready m x fun i => startSet (s i) := by
    apply G.vertices.keep
    intro J j y r u hu _
    exact (Ready.fixed _ _ (0:ℚ)).ratLt ((G.vertices.via r).readTable (hs.proj2.proj2.via r) hu)
  exact (Capped.field G.vertices).cycle (f:=fun i => Closure.expand (stepTo (a i) (s i)))
    G.vertices.totalCount h₀ (fun _ _ _ => trivial)
      fun r _ hz _ => ((G.residual hs).via r).spread hz

theorem origin (hw : Ready m x w) : Ready m x fun i => Closure.start (w i) :=
  (G.vertices.table (f:=fun _ _ => 0) fun ⦃_ _ _⦄ _ _ _ => Ready.fixed _ _ (0:ℕ)).zip
    (((G.vertices.pairSpace G.vertices).table (f:=fun _ _ => (0:ℚ)) fun ⦃_ _ _⦄ _ _ _ =>
      Ready.fixed _ _ (0:ℚ)).zip hw)
theorem raise (hs : Ready m x s) (hu : Ready m x u) :
    Ready m x fun i => Closure.up (s i) (u i) := by
  refine Ready.zip (G.vertices.table (f:=fun i => (Closure.up (s i) (u i)).1) ?_) hs.proj2
  intro J j y r v hv
  have ht := (G.vertices.via r).readTable (hs.proj1.via r) hv
  exact (hv.eq (hu.via r)).ite (ht.addNat (Ready.fixed _ _ 1)) ht
end SupportGraph

end
end Tempo.Joint
