import RP.SF165LP.Emit
import RP.SF165LP.Sparse

/-! Compute the sparse journal matrix directly. The conservation loop
ranges over distinct components of the prefix and includes only the
nonzero signed incidences. A final filter also trims all other rows
and the objective. -/

namespace R65.Journal
noncomputable section
open QCode Finset R67 R67.Orders Tempo.Joint
open scoped Classical

variable {I : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word}

namespace Spar
section Cleaning
variable {X : I → Type} [∀ i,QCode (X i)]

theorem trim_ready {f : ∀ i,R67.Matrix.Form (X i)} (hf : Ready m x f) :
    Ready m x (fun i => trim (f i)) :=
  hf.components.proj1.zip (hf.components.proj2.filter (fun _ term => term.2 ≠ 0)
    fun _ _ ht _ => ht.proj2.ne (Ready.fixed _ _ (0:ℚ)))

theorem strip_ready {l : ∀ i,R67.Matrix.Rows (X i)} (hl : Ready m x l) :
    Ready m x (fun i => strip (l i)) :=
  hl.map _ fun _ _ h _ => (trim_ready h.sides.proj1).line (trim_ready h.sides.proj2)

theorem clean_ready {E D : I → Type}
    [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)]
    {u : ∀ i,R67.Matrix.Problem (E i) (D i)} (hu : Ready m x u) :
    Ready m x (fun i => clean (u i)) :=
  (trim_ready hu.pairLP.proj1).zip (strip_ready hu.pairLP.proj2)

end Cleaning
end Spar

variable {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {g : ∀ i, Net (V i) (E i) (D i)} {P : ∀ i, Finset (E i)}
    {a : ∀ i, R67.Front (E i) (D i)} {av : ∀ i, Finset (E i) → ℚ}

namespace Spar

omit [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] in
theorem incident_ready (hg : Given m x g) {W : ∀ i,Finset (V i)} (hw : Ready m x W) :
    Ready m x (fun i => incident (g i) (W i)) := by
  have ht : CanCall m x (fun i => Net.tag (W i)) :=
    fun ⦃_ _ _⦄ r _ hv => (hw.via r).tag hv
  exact hg.edges.keep _ fun r _ he _ => (hg.delta ht r _ he).ne (Ready.fixed _ _ (0:ℚ))

omit [∀ i,DecidableEq (D i)] in
theorem blockRows_ready (hg : Given m x g) (hp : Ready m x P)
    {d : ∀ i,D i} (hd : Ready m x d) :
    Ready m x (fun i => blockRows (g i) (P i) (d i)) := by
  apply (hg.parts hp).each
  intro J j y r W hw
  have h := hg.via r
  have ht : CanCall (m ∘ j) y (fun i => Net.tag (W i)) :=
    fun ⦃_ _ _⦄ u _ hv => (hw.via u).tag hv
  have b := (h.required ht (hd.via r)).constant (fun i => Key (E (j i)) (D (j i)))
  have q := (incident_ready h hw).weighted (v:=fun i => R67.Matrix.Id.flow (d (j i)))
    (fun ⦃_ _ _⦄ t _ he => (hd.via (r.comp t)).flowVar he) (h.delta ht)
  exact (b.line q).cons (q.line b).unit

omit [∀ i,DecidableEq (D i)] in
theorem supportRows_ready (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => supportRows (g i) (P i)) :=
  (hg.capacities hp).append (hg.names.each _ fun r _ hd =>
    ((hg.via r).guarded hd).append (blockRows_ready (hg.via r) (hp.via r) hd))

theorem blockTree_ready (hg : Given m x g) (hf : CanCall m x a)
    (hav : CanCall m x av) (hp : Ready m x P) (n : ℕ) :
    Ready m x (fun i => blockTree (g i) (a i) (av i) (order (E i)) n (P i)) := by
  induction n generalizing I with
  | zero => exact supportRows_ready hg hp
  | succ n ih =>
    simp only [blockTree]
    apply (supportRows_ready hg hp).append
    apply (hg.serves hp).ite (Ready.nil ..)
    apply ((caps_ready hg hp).append (charges_ready hg hf hav hp)).append
    apply (Ready.fixed m x (univ : Finset Sale.Slot)).each
    intro J j y r t ht
    have hg' := hg.via r
    have hf' := hf.via r
    have hp' := hp.via r
    have child := ih hg' hf' (hav.via r) (nextP_ready hg' hf' hp' ht)
    exact (across_ready hg' hf' hp' ht).append
      (child.renamed (ht.moveEmb (fun i => E (j i)) (fun i => D (j i))))

theorem blockMatrix_ready (hg : Given m x g) (hf : CanCall m x a)
    (hav : CanCall m x av) (n : ℕ) :
    Ready m x (fun i => blockMatrix (g i) (a i) (av i) (order (E i)) n) := by
  have first := (Ready.fixed m x zeroCode).moveId E D
  have descendants := (blockTree_ready hg hf hav hg.free n).renamed first
  have full := (edgeGate_ready hg first).append descendants
  have base := supportRows_ready hg (Ready.vac m x E)
  exact hg.objective.zip (hg.root.append (base.append (hg.possible.ite full (Ready.nil ..))))

end Spar

/-- The exact sparse problem, including its objective, on both resource scales. -/
theorem emit_sparse_ready (hg : Given m x g) (hf : CanCall m x a)
    (hav : CanCall m x av) (n : ℕ) :
    Ready m x (fun i => Spar.sparse (g i) (a i) (av i) (order (E i)) n) :=
  Spar.clean_ready (Spar.blockMatrix_ready hg hf hav n)

end
end R65.Journal
