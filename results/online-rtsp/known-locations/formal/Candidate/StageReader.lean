import Candidate.SameChoice
namespace OnlineRTSP.Bit
open Network Stack Deterministic
variable {J : Nat} {I : Type} {n : I → Nat} {s : I → Expr}
    {P : I → StartCase J} {r : ∀ i, Calendar (P i).n}


structure StartRead {J : Nat} (n : I → Nat) (s : I → Expr) (P : I → StartCase J)
    (r : ∀ i, Calendar (P i).n) : Prop where
  ground : Ground n s (fun i => geometry (P i).data) (fun i => sites (P i).n) (fun i => (P i).se)
  lower : Scan n s (fun i => (P i).se) (fun i => (P i).fine)
  upper : Scan n s (fun i => (P i).se) (fun i => (P i).coarse)
  line : Calc n s (fun i => (P i).line)
  setup : Ready n s (fun i => settings (P i).cell)
  prize : Ready n s (fun i => penalty (P i).cell.target)
  dates : Apply n s (fun i => Geo.reveal (r i))

theorem StartRead.root (h : StartRead n s P r) :
    Calc n s (fun i => (none : Site (P i).n)) := PT.const h.line.input .tip

theorem StartRead.chosen (h : StartRead n s P r) :
    Calc n s (fun i => (P i).chosen) :=
  h.ground.sitesChosen h.upper h.root h.line (c:=fun i => (P i).cell)
    h.setup.snd.snd.snd.fst h.prize J

theorem StartRead.trip (h : StartRead n s P r) :
    Calc n s (fun i => (P i).trip (r i)) ∧ Apply n s (fun i => (P i).rest (r i)) := by
  have q : Ready n s (fun i => proportion (P i).cell.target) := h.setup.snd.snd.snd.fst
  have B : Ready n s (fun i => basis (P i).cell.target) := h.setup.fst
  exact h.ground.departed h.lower h.upper h.root q (K:=fun _ => 2*Geo.sparseFactor J)
    (fun i => (P i).metric) (fun i => (P i).allowed.1) h.dates h.chosen B

theorem StartRead.ready (h : StartRead n s P r) :
    Ready n s (fun i => (P i).ready (r i)) := by
  have now := h.trip.1.fst.use
  apply h.ground.vertices.data.every
  intro U z p x ctx v
  exact ((h.dates p x ctx v).use.ratLe (now.pull p ctx)).calc

theorem StartRead.offer (h : StartRead n s P r) :
    Calc n s (fun i => ((P i).atBase (r i)).result) := by
  obtain ⟨log,left⟩ := h.trip
  have mask : PendingBits n s (fun i => Geo.reveal (r i)) (fun i => ((P i).trip (r i)).1) :=
    fun ⦃_ _⦄ p x ctx v => ((log.fst.use.pull p ctx).ratLt (h.dates p x ctx v).use).calc
  exact h.ground.arrivalPlan h.lower h.upper h.root log.completed h.line
    (c:=fun i => (P i).cell) h.setup log.fst.use mask left J (fun i => (P i).metric)
    (fun i => ((P i).actual (r i)).returned.stock) (fun i => (P i).unit)

theorem StartRead.close (h : StartRead n s P r) :
    Calc n s (fun i => (P i).lastRide (r i)) := by
  obtain ⟨log,left⟩ := h.trip
  exact h.ground.closeTrip h.upper h.root log.completed left h.line h.dates log.fst.use

end OnlineRTSP.Bit
