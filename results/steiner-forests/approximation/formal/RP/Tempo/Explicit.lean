import RP.Tempo.Control
namespace Tempo
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R85.Pack R85.Orders R85.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}

open R85.Matrix
variable {A : ∀ i,Finset (Fin (M i).count)} {l : ∀ i,V i → Bit}
    {front : ∀ i,R85.Front (E i) (D i)}
    {rows : ∀ i,R85.Matrix.Rows (R85.Matrix.Id (E i) (D i))}

variable {lp : ∀ i,R85.Matrix.Problem (E i) (D i)}

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.pairLP (hl : Ready m x lp) :
    Ready m x (fun i => ((lp i).minimize,(lp i).rows)) := hl

namespace Given
variable (hg : Given m x g)
include hg

theorem subtree (hf : CanCall m x front) (hp : Ready m x P) (n : ℕ) :
    Ready m x (fun i => R85.Matrix.subtree (g i) (front i) (order (E i)) n (P i)) := by
  induction n generalizing I with
  | zero => exact hg.supports hp
  | succ n ih =>
    simp only [R85.Matrix.subtree]
    apply (hg.supports hp).append
    apply ((hg.limits hp).append (hg.control hp hf)).append
    apply (Ready.fixed m x (univ:Finset Slot)).each
    intro J j y r t ht
    have h := hg.via r
    have he := hf.via r
    have hk := hp.via r
    have hv := ih h he (h.bookedSet hk he ht)
    exact (h.gate hk he ht).append
      (hv.renamed (ht.moveId (fun i => E (j i)) (fun i => D (j i))))

theorem system :
    Ready m x (fun i => R85.Matrix.system (g i)) :=
  hg.objective.zip (hg.root.append (hg.subtree hg.front hg.free R85.depth))

omit [(i : I) → DecidableEq (D i)] in
theorem initialRows :
    Ready m x (fun i => Solver.initialRows (g i)) :=
  hg.objective.zip (hg.root.append (hg.supports hg.free))

theorem linear :
    Ready m x (fun i => Solver.program (g i)) :=
  hg.possible.ite ((hg.guard hg.edges.serial).ite hg.initialRows hg.system) hg.initialRows
end Given
end Tempo

namespace Tempo.Source.Sheet
open QCode R85 R85.Input Stack
noncomputable section
def matrix (p : Sheet) := Sparse.program p.a

theorem explicit (m : Scale) : Ready m supply matrix := (given m).linear

theorem lp_time : Resource count bits supply (fun p => word p.matrix) :=
  efficient explicit

theorem joint : Resource count bits supply (fun p => word (p.answer,p.matrix)) :=
  efficient (fun m => (run m).zip (explicit m))

theorem same_output :
    ∃ c : Cmd, ∃ k : ℕ, ∀ p : Sheet,
      Complete c (encode p.supply) (encode (word (p.answer,p.matrix)))
        (min ((p.bits+2)^k) (((encode p.supply).length+2)^k)) ∧
      ∀ h : Option (Finset p.a.ID),∀ a : R85.Matrix.Problem p.a.ID p.a.Name,∀ t,
        Complete c (encode p.supply) (encode (word (h,a))) t →
          h=Sparse.solve p.a ∧ a=Sparse.program p.a := by
  obtain ⟨c,k,hc⟩ := joint.binary
  exact ⟨c,k,fun p => ⟨hc p,fun _ _ _ e =>
    Prod.mk.inj (QCode.sep (Bin.inj_wire (single_output e (hc p))))⟩⟩
end
end Tempo.Source.Sheet
