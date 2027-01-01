import RP.SF165LP.Produce
import RP.SF165LP.SparSystem
import RP.SF165LP.EmitSpar

/-!
Derive bit programs from the publicly computable coefficients of this LP.
The combined output keeps the original answer; the separate sparse printer
uses the prefix-free table serialization of the previous implementation.
-/
namespace R65.Journal
noncomputable section
open QCode R67 Tempo Tempo.Source Tempo.Joint Tempo.Stack
open scoped Classical

variable {I : Type}

theorem ready_sheet (m : I → Scale) (a : I → Sheet) :
    Ready m (fun i => (a i).supply) (fun i => Spar.compressed (a i)) := by
  have hg := allGraphs m a
  exact emit_sparse_ready hg (public_book hg) (public_mean hg) (R65.depth Sale.M)

def pair (s : Sheet) := word (App.concrete s,Spar.compressed s)

/-- Simultaneous rational computation and five-stack bit time. -/
theorem combined_time :
    Operational Sheet.count Sheet.bits Sheet.supply pair := by
  apply Strong.lowered _ (Sheet.uniform .limbs)
  refine same_program (Sheet.uniform .cells) (Sheet.uniform .limbs) ?_
  have hg := allGraphs (I:=Sheet × Scale) Prod.snd Prod.fst
  have hm : FastRule (App.algorithm Rate.p3 App.span) :=
    App.Cost.fast Rate.p3 App.span App.allQueries
  have ha := hg.finish (levelsReady hm hg hg.free (R65.depth Sale.M))
  exact (ha.zip (ready_sheet (I:=Sheet × Scale) Prod.snd Prod.fst)).use

/-- Version with the LP as sole output and self-delimiting identifiers. -/
def file (s : Sheet) := R67.Wire.table (Spar.compressed s)

theorem as_tokens (m : I → Scale) (a : I → Sheet) :
    Ready m (fun i => (a i).supply) (fun i => Write.table (Spar.compressed (a i))) := by
  have hg := allGraphs m a
  have hd : Meter m (fun i => (a i).supply) (fun i => (a i).a.needs.length) :=
    hg.names.totalCount.change fun i => Fintype.card_fin _
  exact Ready.outputFields hd (ready_sheet m a)

theorem print_time : ∃ b : Cmd, ∃ k : ℕ, ∀ p : Sheet,
    Complete b (encode p.supply) (file p)
      (min ((p.bits+2)^k) (((encode p.supply).length+2)^k)) := by
  have hu : Tempo.Ready .limbs Sheet.supply (fun i => Write.table (Spar.compressed i)) := by
    obtain ⟨p,hp,_⟩ := (as_tokens (I:=Sheet) (fun _ => .limbs) id).use
    exact ⟨p,hp⟩
  obtain ⟨c,e,he⟩ := print_words hu
  obtain ⟨k,hk⟩ := ((Sheet.uniform .limbs).add (Small.const _ 2)).pow e
  refine ⟨c,max k e,fun p => ?_⟩
  have ht := he p
  rw [Write.exact] at ht
  apply more ht
  apply le_min
  · exact (hk p).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (measure (p.supply)).1 2) e).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right ..))

theorem unique_matrix : ∃ b : Cmd, ∃ k : ℕ, ∀ p : Sheet,
    Complete b (encode p.supply) (file p)
      (min ((p.bits+2)^k) (((encode p.supply).length+2)^k)) ∧
    (∀ Z : R67.Matrix.Problem p.a.ID p.a.Name, ∀ u,
      Complete b (encode p.supply) (Wire.table Z) u → Z = Spar.compressed p) ∧
    (file p).length ≤ ((encode p.supply).length+2)^k := by
  obtain ⟨b,k,hc⟩ := print_time
  refine ⟨b,k,fun p => ⟨hc p,fun Z _ hz => Wire.faithful (single_output hz (hc p)),?_⟩⟩
  obtain ⟨t,_,hu⟩ := hc p
  exact (Nat.le_add_left ..).trans (hu.trans (min_le_right ..))

end
end R65.Journal

