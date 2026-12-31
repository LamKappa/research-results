import RP.SF167.InterfaceData
namespace Tempo.Joint
open QCode R67 R67.Input Tempo.Source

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

namespace Tempo.Source.Sheet
open QCode R67 R67.Input Stack
noncomputable section

theorem wire : ∃ b : Cmd, ∃ k : ℕ, ∀ p : Sheet,
    Complete b (encode p.supply) (Sparse.encode p.a)
      (min ((p.bits+2)^k) (((encode p.supply).length+2)^k)) := by
  have hu : Ready .limbs supply labels := by
    obtain ⟨p,hp,_⟩ := (Joint.asFields (I:=Sheet) (fun _ => .limbs) id).use
    exact ⟨p,hp⟩
  obtain ⟨c,e,he⟩ := print_words hu
  obtain ⟨k,hk⟩ := ((uniform .limbs).add (Small.const _ 2)).pow e
  refine ⟨c,max k e,fun p => ?_⟩
  have ht := he p
  rw [labels,Write.exact] at ht
  apply more ht
  apply le_min
  · exact (hk p).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (measure (p.supply)).1 2) e).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right ..))

theorem print :
    ∃ b : Cmd, ∃ k : ℕ, ∀ p : Sheet,
      Complete b (encode p.supply) (Sparse.encode p.a)
        (min ((p.bits+2)^k) (((encode p.supply).length+2)^k)) ∧
      (∀ Z : R67.Matrix.Problem p.a.ID p.a.Name, ∀ u,
        Complete b (encode p.supply) (Wire.table Z) u → Z=Sparse.program p.a) ∧
      ((R67.Matrix.realCosts p.matrix).Nonempty ↔ p.a.graph.possible) ∧
      (∀ F,p.a.graph.serves F →
        ∃ z,R67.Matrix.original z=Net.paidBits F ∧ R67.Matrix.holds p.matrix.rows z) := by
  obtain ⟨c,k,hc⟩ := wire
  exact ⟨c,k,fun p => ⟨hc p,
    fun Z _ e => (Sparse.distinct p.a Z).mp (single_output e (hc p)),
    Sparse.genuine _,fun F h => Sparse.valid_for_all _ h⟩⟩

end
end Tempo.Source.Sheet
