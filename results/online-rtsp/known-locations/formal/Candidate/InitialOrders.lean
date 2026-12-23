import Candidate.BinFields
import Candidate.OpeningMap
import Candidate.ReadMap
namespace OnlineRTSP.Bit
open Stack Network Geo Controller Deterministic
variable {I A : Type} {N n : I → Nat} {s : I → Expr} {m : ∀ i, MapData (n i)}
    {d : ∀ i, Data (n i)} {r : ∀ i, Calendar (n i)} {k u : I → Rat} {J : Nat}

theorem ViewMap.charges (h : ViewMap N s m) :
    Apply N s (fun i => (m i).charges) := h.raw.faces h.high

theorem ViewMap.positive (h : ViewMap N s m) :
    Calc N s (fun i => (m i).positives) :=
  h.raw.positiveCenters h.high h.root

theorem ViewMap.batches (h : ViewMap N s m) : ReadBins N s (fun i => (m i).four) :=
  read_batches h.positive h.charges (fun i => (m i).nonnegative)

theorem ViewMap.weights (h : ViewMap N s m) : Values N s (fun i => (m i).totals) :=
  h.batches.totals h.charges

theorem ViewMap.leaf (h : ViewMap N s m) (valid : ∀ i, UnitInput (m i) J)
    (small : ∀ i, (m i).routeCost≤45/100) :
    FiniteCell N s (fun i => (m i).leaf.1) :=
  picked_bits h.routeCost h.weights (μ:=fun i => (m i).leaf.2)
    (fun i => (MapData.four_leaves (valid i) (small i)).1)

theorem ViewMap.first (h : ViewMap N s m) (valid : ∀ i, UnitInput (m i) J)
    (small : ∀ i, (m i).routeCost≤45/100)
    (seen : Apply N s (fun i => reveal (r i))) :
    StartRead N s (fun i => (m i).first (valid i) (small i)) r := by
  exact ⟨h.raw,h.low,h.high,h.line,h.leaf valid small settings,
    h.leaf valid small (fun v => penalty v.target),seen⟩

end OnlineRTSP.Bit

