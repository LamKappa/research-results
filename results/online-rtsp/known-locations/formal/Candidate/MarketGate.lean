import Candidate.CommonScale
import Candidate.ReadMap
namespace OnlineRTSP.Bit
open Stack Network Geo Dilation Controller
variable {I A : Type} {N n : I → Nat} {s : I → Expr} {m : ∀ i, MapData (n i)}
    {d : ∀ i, Data (n i)} {r : ∀ i, Calendar (n i)} {k u : I → Rat} {J : Nat}

variable {b : Nat} {p : Controller.Plan b} {seed : I → Seed b}

def PricedCode (J : Nat) (p : Controller.Plan b) (test : Rat → Prop) :=
  ∀ {I : Type} {N n : I → Nat} {s : I → Expr} {m : ∀ i, MapData (n i)}
    {r : ∀ i, Calendar (n i)} (e : I → Seed b), ViewMap N s m →
    Apply N s (fun i => Geo.reveal (r i)) → Ready N s (fun i => (e i).val) →
    (∀ i, OnlineRTSP.Valid (r i)) → (∀ i, UnitInput (m i) J) →
    (∀ i, test (m i).routeCost) →
    Calc N s (fun i => (p (m i) (e i) (r i)).2)

theorem new_dates (a : Apply N s (fun i => Geo.reveal (r i))) (v : Ready N s k) :
    Apply N s (fun i => Geo.reveal (changeClock (k i) (r i))) := by
  simp only [reveal_commutes];exact a.zoomTime v

theorem PricedCode.ready (proof : PricedCode J p (fun _ => True))
    (h : ViewMap N s m) (clock : Apply N s (fun i => Geo.reveal (r i)))
    (coin : Ready N s (fun i => (seed i).val)) (dates : ∀ i, OnlineRTSP.Valid (r i))
    (strict : ∀ i, Strict (m i).data) (zero : ∀ i, ZeroWork (m i).data)
    (size : ∀ i, 0<n i) (fixed : ∀ i, MapData.Correct (m i) J)
    (alive : ∀ i, 0<(m i).price) :
    Script N s (fun i => policyAt p (m i) (alive i) (seed i) (r i)) := by
  have unitCost := (h.price.const 1).ratDiv h.price
  have run := proof seed (h.scaled unitCost (fun i => one_pos (alive i)))
    (new_dates clock unitCost) coin (fun i => valid_time (one_pos (alive i)) (dates i))
    (fun i => Controller.fit (fixed i) (alive i) (strict i) (zero i) (size i)) (fun _ => trivial)
  exact (run.stretchClock h.price).issue

theorem PricedCode.selected (proof : PricedCode J p (fun _ => True))
    (big : 77*epochs≤J) : CoreProgram (Controller.program J p) := by
  intro I N s n d r seed input _ coin size st z dates
  have h := input.publicMap J
  have bit := (h.price.const 0).ratLt h.price
  change Ready N s (fun i => entries (decideAt p (Controller.make (d i) J) (seed i) (r i)))
  apply bit.choose
  · apply (h.waitAll input.clock).snd.issue.values.reindex Subtype.val |>.same
    intro j;rw [decideAt,dite_eq_right (of_decide_eq_false j.property)]
  · let T := {i // decide (0<(Controller.make (d i) J).price)=true}
    let f : T → I := Subtype.val
    have v := proof.ready (seed:=fun j => seed (f j)) (h.reindex f) (input.reindex f).clock
      (coin.reindex f) (fun j => dates (f j)) (fun j => st _) (fun j => z _) (fun j => size _)
      (fun j => MapData.constructed _ big) (fun j => of_decide_eq_true j.property)
    exact v.values.same (fun j => by rw [decideAt,dite_eq_left (of_decide_eq_true j.property)])

end OnlineRTSP.Bit

