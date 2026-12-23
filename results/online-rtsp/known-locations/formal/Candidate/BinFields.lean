import Candidate.PackTape
import Candidate.GroupPrices
import Candidate.DecisionBits
namespace OnlineRTSP.Bit
open Stack Batch Deterministic
variable {I J : Type} {n : I → Nat} {s : I → Expr}
    {α : Type} {A : I → Type} [ca : ∀ i, Codec (A i)]
    {l : ∀ i, List (A i)} {w : ∀ i,A i → Rat}

variable {X : ∀ i, List (Block (A i))}

theorem display_index {l : List (Block α)} (h : l.length=4) (j : Index) :
    ((l.map displayBin)[j.val]?).getD (blankBin α)=displayBin (buckets l j) := by
  obtain ⟨a,b,c,d,rfl⟩ := list4 h
  rcases choices j with rfl|rfl|rfl|rfl <;> rfl

structure ReadBins (n : I → Nat) (s : I → Expr) (X : ∀ i, List (Block (A i))) : Prop where
  bins : Calc n s (fun i => (X i).map displayBin)
  four : ∀ i,(X i).length=4

theorem read_batches (h : Calc n s l) (m : Apply n s w) (nn : ∀ i a,0≤w i a) :
    ReadBins n s (fun i => Batch.pack (w i) (l i)) :=
  ⟨h.batch m,fun i => (pack_spec _ (nn i)).four⟩

theorem ReadBins.atIndex (h : ReadBins n s X) (j : Index) :
    Calc n s (fun i => displayBin (buckets (X i) j)) :=
  ((h.bins.index (h.bins.code.const j.val)).getD (read_empty (A:=A) h.bins.input)).same
    (fun i => display_index (h.four i) j)

theorem ReadBins.totals (h : ReadBins n s X) (cost : Apply n s w) :
    Values n s (fun i => point (w i) (X i)) :=
  fun j => (cost.binSum.atArg (h.atIndex j)).use.same (fun _ => sum_bin ..)

theorem ReadBins.bucket (h : ReadBins n s X) (j : Index) :
    Calc n s (fun i => ids (buckets (X i) j)) :=
  (h.atIndex j).contents.same (fun _ => members_all _)

theorem ReadBins.single (h : ReadBins n s X) (j : Index) :
    Ready n s (fun i => singleton (buckets (X i) j)) :=
  (h.atIndex j).fst.use.same (fun i => by cases buckets (X i) j <;> rfl)

theorem ReadBins.side (h : ReadBins n s X) (j : Index) (which : Bool) :
    Calc n s (fun i => ids (Deterministic.side (buckets (X i) j) which)) := by
  have a := h.atIndex j
  have blank : Calc n s (fun i => ([] : List (A i))) := PT.const a.input .tip
  exact (Calc.ifThen a.fst.use blank (Calc.ifThen (a.code.const which)
    a.snd.snd a.snd.fst)).same (fun i => by cases buckets (X i) j <;> cases which <;> rfl)

end OnlineRTSP.Bit

