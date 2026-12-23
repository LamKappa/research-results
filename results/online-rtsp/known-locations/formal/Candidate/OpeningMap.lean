import Candidate.ControllerGate
import Candidate.PublicFirst
namespace OnlineRTSP.Controller
open Network Geo Deterministic
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

namespace MapData
variable {m : MapData n}

def charges (m : MapData n) := face (geometry m.data) (sites n) m.balls m.stop
def positives (m : MapData n) :=
  (backbone (geometry m.data) (sites n) m.balls m.stop none).filter
    (fun x => decide (0<m.charges x))
def four (m : MapData n) := Batch.pack m.charges m.positives
def totals (m : MapData n) := point m.charges m.four
def count (m : MapData n) := active m.totals

def leaf (m : MapData n) :=
  (pickCell m.routeCost m.totals).getD (⟨⟨0,0,0,0,false,.whole (.plain ⟨0,0⟩)⟩,
    ⟨0,0,1⟩,roots 0⟩,fun _ => 0)

theorem nonnegative (m : MapData n) : ∀ x,0≤m.charges x :=
  face_nonneg all_sites (Bit.unique_sites n) _ _ _

theorem sum_all (v : UnitInput m J) : sumOn m.positives m.charges=1 := by
  unfold positives charges
  rw [live_sum,full_faces v.proper.geom]
  · exact v.unit
  · intro x _ fail
    have z := m.nonnegative x
    unfold charges at z
    grind

theorem four_leaves (v : UnitInput m J) (small : m.routeCost≤45/100) :
    pickCell m.routeCost m.totals=some m.leaf ∧
    AllowedTarget m.count.val m.routeCost m.leaf.1.target := by
  have ord : Ordered m.totals := pack_ordered m.nonnegative (sum_all v)
  obtain ⟨_,e,yes,_,claim⟩ := pickCell_spec ord m.routeCost (Route.via_pos ..) small
  have same : m.leaf=e := by rw [leaf,yes];rfl
  rw [same]
  exact ⟨yes,claim.2.2.1⟩

def first (m : MapData n) (v : UnitInput m J) (small : m.routeCost≤45/100) : StartCase J :=
  ⟨n,m.data,m.balls,m.start,m.stop,m.line,m.leaf.1,m.count.val,v.proper.geom,v.zero,v.proper.near,
    v.unit,small,(four_leaves v small).2⟩

theorem underlying (m : MapData n) (X : List (Site n)) (left : Site n → List (Site n)) :
    let u := balanceBook (geometry m.data) (sites n) m.balls m.stop none X left
    u.clients=m.positives ∧ u.mu=m.charges ∧ bins u=m.four ∧ vectorize u u.mu=m.totals ∧
    activeCount u=m.count := ⟨rfl,rfl,rfl,rfl,rfl⟩

end MapData

end OnlineRTSP.Controller

