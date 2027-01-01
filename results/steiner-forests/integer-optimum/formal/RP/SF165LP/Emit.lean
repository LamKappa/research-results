import RP.SF165LP.MatrixReady
import RP.SF165.Sale.Dispatch

/-! Uniform construction of the journal LP as an explicit list of rows.
The public book and the pre-replay mean are callable on prefixes. The
only slot alphabet used for rounding and child enumeration is Sale.Slot.
The output primitives and support rows are from RP.SF167.SyncFile. -/

namespace R65.Journal
noncomputable section
open QCode Finset R67 R67.Orders Tempo.Joint
open scoped Classical

variable {I : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word}
    {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {g : ∀ i, Net (V i) (E i) (D i)} {P : ∀ i, Finset (E i)}
    {a : ∀ i, R67.Front (E i) (D i)} {av : ∀ i, Finset (E i) → ℚ}
    {t : I → Sale.Slot}

/-- Round on the observed signatures and recover the actual surviving claims
from the selected indexed orders on the very same slot. -/
theorem invoice_ready (hg : Given m x g) (hf : CanCall m x a)
    (hp : Ready m x P) (ht : Ready m x t) :
    Ready m x (fun i => invoice (g i) (a i) (order (E i)) (P i) (t i)) := by
  have hm := hf.atValue hp
  have hr := ((hg.ordinaryData hp).rounded65 hm).change (fun _ => Sale.same_round ..)
  exact hg.secure hm (hm.chosen65 hr ht)

theorem nextP_ready (hg : Given m x g) (hf : CanCall m x a)
    (hp : Ready m x P) (ht : Ready m x t) :
    Ready m x (fun i => nextP (g i) (a i) (order (E i)) (P i) (t i)) :=
  hp.union (invoice_ready hg hf hp ht).bidFields.proj1

theorem claimForm_ready (hg : Given m x g) (hf : CanCall m x a)
    (hp : Ready m x P) (ht : Ready m x t) :
    Ready m x (fun i => claimForm (g i) (a i) (order (E i)) (P i) (t i)) := by
  have hs := (invoice_ready hg hf hp ht).bidFields.proj2.proj2.inter (hg.ordinaryData hp).labels
  exact hs.weighted (fun ⦃_ _ _⦄ _ _ h => h.rebate _) (CanCall.fixed _ _ _ (1:ℚ))

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] in
theorem edgeGate_ready {σ : ∀ i, Key (E i) (D i) → Key (E i) (D i)}
    (hg : Given m x g) (hσ : CanCall m x σ) :
    Ready m x (fun i => edgeGate (E i) (D i) (σ i)) := by
  apply hg.edges.each
  intro J j y r _ he
  have hu := he.edgeVar (fun i => D (j i))
  exact ((hσ r _ hu).var.line hu.var).unit

theorem across_ready (hg : Given m x g) (hf : CanCall m x a)
    (hp : Ready m x P) (ht : Ready m x t) :
    Ready m x (fun i => across (g i) (a i) (order (E i)) (P i) (t i)) := by
  have move := ht.moveEmb E D
  have terms := (hg.current.rename move).plus (claimForm_ready hg hf hp ht)
  exact (edgeGate_ready hg move).append (terms.line hg.current).unit

omit [∀ i,DecidableEq (D i)] in
theorem caps_ready (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => caps (g i) (order (E i)) (P i)) := by
  have hh := hg.ordinaryData hp
  apply hh.labels.each
  intro J j y r _ ha
  have hv := (ha.rebate (fun i => E (j i))).var
  have hc := (Ready.fixed _ _ Sale.refundCap).mul ((hh.via r).exposure ha)
  exact ((Ready.literal _ y _ 0).line hv).cons (hv.line (hc.constant _)).unit

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] in
/-- The sum uses the actual count, prices and masses of this prefix's book. -/
theorem bookCost_ready (hg : Given m x g) (hf : CanCall m x a) (hp : Ready m x P) :
    Ready m x (fun i => (a i (P i)).C (g i)) := by
  have hm := hf.atValue hp
  apply hm.papers.ids.setSum
  intro J j y r u hu _
  exact (hm.massAt r u hu).mul ((hg.via r).bill (hm.bidAt r u hu).bidFields.proj1)

omit [∀ i,DecidableEq (D i)] in
theorem charges_ready (hg : Given m x g) (hf : CanCall m x a)
    (hav : CanCall m x av) (hp : Ready m x P) :
    Ready m x (fun i => charges (g i) (a i) (av i) (order (E i)) (P i)) := by
  let X := fun i => Key (E i) (D i)
  have hY := (hg.ordinaryData hp).volume
  have ht := hg.current
  have hA := (Ready.ceiling m x E D).var
  have h₁ := (Ready.literal m x X 0).line hA
  have base := ((Ready.fixed m x (2*Cfg.μ*Cfg.u)).mul hY).constant X
  have clock := (Ready.fixed m x (Clock.k'+Clock.err)).times ht
  have award := (Ready.fixed m x (Cfg.μ*Cfg.p)).times hA
  have h₂ := ((hav.atValue hp).constant X).line ((base.plus clock).plus award)
  have price := Ready.fixed m x Cfg.p
  have spent := price.mul (bookCost_ready hg hf hp)
  have lhs := ((price.times hA).shift spent).plus
    ((Ready.fixed m x (-Sale.J)).times (hg.earnings hp hf))
  have rhs := ((Ready.fixed m x (2*Cfg.u)).times
    (ht.shift hY.negate)).plus ((Ready.fixed m x Cfg.ν).times ht)
  exact h₁.cons (h₂.cons (lhs.line rhs).unit)

/-- A served prefix emits only its own support. Every other internal node
emits all slots and renames each child's full matrix with the same slot key. -/
theorem tree_ready (hg : Given m x g) (hf : CanCall m x a)
    (hav : CanCall m x av) (hp : Ready m x P) (n : ℕ) :
    Ready m x (fun i => tree (g i) (a i) (av i) (order (E i)) n (P i)) := by
  induction n generalizing I with
  | zero => exact hg.supports hp
  | succ n ih =>
    simp only [tree]
    apply (hg.supports hp).append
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

/-- Uniform on the two resource scales, for each fixed depth. -/
theorem emit_ready (hg : Given m x g) (hf : CanCall m x a)
    (hav : CanCall m x av) (n : ℕ) :
    Ready m x (fun i => matrix (g i) (a i) (av i) (order (E i)) n) := by
  have first := (Ready.fixed m x zeroCode).moveId E D
  have descendants := (tree_ready hg hf hav hg.free n).renamed first
  have full := (edgeGate_ready hg first).append descendants
  have base := hg.supports (Ready.vac m x E)
  exact hg.objective.zip (hg.root.append (base.append (hg.possible.ite full (Ready.nil ..))))

end
end R65.Journal
