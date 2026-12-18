import RP.Tempo.SyncRead
namespace Tempo.Joint
open QCode Stack

variable {I : Type} {s b : I → ℕ} {x y : I → Word}

def Operational (s b : I → ℕ) (x y : I → Word) :=
  ∃ p : Tempo.Program, ∃ c : Bin.Code, ∃ k d e : ℕ, ∀ i,
    Executes p k d (x i) (y i) (s i) (b i) ∧
    Arithmetic.eval p (x i)=y i ∧
    (c.run (Bin.enc (x i))).1=Bin.enc (Arithmetic.eval p (x i)) ∧
    Complete (lower c) (encode (x i)) (encode (y i))
       (min ((b i+2)^e) (((encode (x i)).length+2)^e))

theorem Executes.arithmetic {p : Tempo.Program} {x y : Word} {k d n b : ℕ}
    (h : Executes p k d x y n b) : Arithmetic.eval p x=y :=
  let ⟨_,e,_⟩ := h.history
  (Arithmetic.computes e).1

theorem Strong.lowered (h : Strong s b x y)
    (hx : Small b (fun i => Scale.limbs.size (x i))) :
    Operational s b x y := by
  obtain ⟨p,k,d,hp,hr⟩ := h
  obtain ⟨c,e,hc⟩ := Bin.compiled (w:=x) (u:=y) ⟨p,hp .limbs⟩
  have ha := (Small.const _ (factor c+2)).mul
    (((Small.refl (fun i => Scale.limbs.size (x i))).add (Small.const _ 2)).pow e)
  obtain ⟨u,hu⟩ := hx.trans ha
  have hy := (Small.refl (fun i => (encode (x i)).length)).mono
    (g:=fun i => Scale.limbs.size (x i)) (fun _ => (measure _).1)
  obtain ⟨v,hv⟩ := hy.trans ha
  refine ⟨p,c,k,d,max u v,fun i => ⟨hr i,(hr i).arithmetic,?_,?_⟩⟩
  · rw [(hr i).arithmetic];exact (hc i).1
  have ht := stack_transfer c (Bin.enc (x i))
  rw [(hc i).1] at ht
  apply more ht
  refine (Nat.mul_le_mul_left _ (hc i).2).trans (le_min ?_ ?_)
  · exact (hu i).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  exact (hv i).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))

open R85 R85.Input Tempo.Source
noncomputable section

theorem deterministic :
    Operational Sheet.count Sheet.bits Sheet.supply Sheet.output :=
  solver.lowered (Sheet.uniform .limbs)

theorem tables :
    Operational Sheet.count Sheet.bits Sheet.supply (fun p => word p.matrix) :=
  matrix.lowered (Sheet.uniform .limbs)

theorem seedCount :
    Operational Sheet.count Sheet.bits Sheet.supply (fun p => word (Sparse.bits p.a)) :=
  budget.lowered (Sheet.uniform .limbs)

theorem drawing :
    Operational (fun t : Toss => t.count) (fun t => t.bits) Toss.input Toss.output :=
  coins.lowered (Toss.size .limbs)

def bundle (p : Sheet) := word (p.answer,p.matrix,Sparse.bits p.a)
theorem one_run :
    Operational Sheet.count Sheet.bits Sheet.supply bundle := by
  have h : Strong Sheet.count Sheet.bits Sheet.supply bundle := by
    refine same_program (Sheet.uniform .cells) (Sheet.uniform .limbs) ?_
    have hg := allGraphs (I:=Sheet × Scale) Prod.snd Prod.fst
    exact (hg.solve.zip (hg.linear.zip hg.seedCount.ready)).use
  exact h.lowered (Sheet.uniform .limbs)

/-- The register program and its five-stack implementation see only
the encoded graph. The second program additionally sees the prescribed
coins. The LP writer has its own bit budget, including raw bit output. -/
theorem complete :
    Operational Sheet.count Sheet.bits Sheet.supply bundle ∧
    Operational (fun t : Toss => t.count) (fun t => t.bits) Toss.input Toss.output ∧
    (∃ cmd : Cmd,∃ k : ℕ,∀ p : Sheet,
      Complete cmd (encode p.supply) (Sparse.encode p.a)
        (min ((p.bits+2)^k) (((encode p.supply).length+2)^k))) ∧
    ∀ p : Sheet,Report.quality p ∧
      Sparse.bits p.a ≤ p.a.edges.length*(261+8*widthOf (Sparse.extent p.a)) ∧
      ∀ j : Fin (2^Sparse.bits p.a), (Toss.seeded p j).answer=Sparse.draw p.a j.val :=
  ⟨one_run,drawing,Sheet.wire,fun p => ⟨Report.correct p,Sparse.budget p.a,Toss.requested p⟩⟩

end
end Tempo.Joint
