import RP.Tempo.SyncBoth
namespace Tempo.Joint
open QCode R85 R85.Input Tempo.Source

noncomputable section
variable {I : Type}

theorem allGraphs (m : I → Scale) (p : I → Sheet) :
    Given m (fun i => (p i).supply) (fun i => (p i).a.core) :=
  Source.from_word m (fun i => (p i).a)

theorem oneGraph (m : I → Scale) (p : I → Sheet) :
    Ready m (fun i => (p i).supply) (fun i => (p i).answer) :=
  (allGraphs m p).solve

theorem asFields (m : I → Scale) (p : I → Sheet) :
    Ready m (fun i => (p i).supply) (fun i => (p i).labels) := by
  have hg := allGraphs m p
  have hd : Meter m (fun i => (p i).supply) (fun i => (p i).a.needs.length) :=
    hg.names.totalCount.change fun i => Fintype.card_fin _
  exact Ready.outputFields hd hg.linear

theorem seeded (m : I → Scale) (p : I → Toss) :
    Ready m (fun i => (p i).input) (fun i => (p i).answer) := by
  let a := fun i => (p i).toSheet
  let z := fun i => (p i).stream
  have h : Refines m (fun i => (a i).supply) (fun i => (p i).input) id :=
    Fast.left (z:=fun i => word (z i)) (Fast.self ..)
  have hg := (allGraphs m a).via h
  have ht : Ready m (fun i => (p i).input) z :=
    Fast.right (y:=fun i => (a i).supply) (Fast.self ..)
  exact hg.sample ht

theorem solver :
    Strong Sheet.count Sheet.bits Sheet.supply Sheet.output :=
  same_program (Sheet.uniform .cells) (Sheet.uniform .limbs)
    (oneGraph Prod.snd Prod.fst).use

theorem budget :
    Strong Sheet.count Sheet.bits Sheet.supply (fun p => word (Sparse.bits p.a)) :=
  same_program (Sheet.uniform .cells) (Sheet.uniform .limbs)
    (allGraphs Prod.snd Prod.fst).seedCount.ready.use

theorem matrix :
    Strong Sheet.count Sheet.bits Sheet.supply (fun p => word p.matrix) :=
  same_program (Sheet.uniform .cells) (Sheet.uniform .limbs)
    (allGraphs Prod.snd Prod.fst).linear.use

theorem tokenized :
    Strong Sheet.count Sheet.bits Sheet.supply (fun p => word p.labels) :=
  same_program (Sheet.uniform .cells) (Sheet.uniform .limbs)
    (asFields Prod.snd Prod.fst).use

theorem coins :
    Strong (fun t : Toss => t.count) (fun t => t.bits) Toss.input Toss.output :=
  same_program (Toss.size .cells) (Toss.size .limbs)
    (seeded Prod.snd Prod.fst).use

theorem common :
    ∃ p : Tempo.Program,∃ k d : ℕ,∀ i : Sheet,
      Executes p k d i.supply (word (i.answer,i.matrix,Sparse.bits i.a)) i.count i.bits ∧
      Report.quality i := by
  have h : Strong Sheet.count Sheet.bits Sheet.supply
      (fun i => word (i.answer,i.matrix,Sparse.bits i.a)) := by
    refine same_program (Sheet.uniform .cells) (Sheet.uniform .limbs) ?_
    have hg := allGraphs (I:=Sheet × Scale) Prod.snd Prod.fst
    exact (hg.solve.zip (hg.linear.zip hg.seedCount.ready)).use
  obtain ⟨p,k,d,_,hp⟩ := h
  exact ⟨p,k,d,fun i => ⟨hp i,Report.correct i⟩⟩
end
end Tempo.Joint
