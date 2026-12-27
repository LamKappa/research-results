import Candidate.Offline2087.DirectionCode
import Candidate.Offline2087.BalanceCode
import Candidate.Offline2087.DispatchBill
/-! All visits and eligibility used in the recovery LP are fixed before
the LP is solved. Inactive copies of vertices project to the final port. -/
namespace Offline2087
open OnlineRTSP OnlineRTSP.Network Color Channel Offer Island

structure Recovery (C V : Type) where
  vs : List V
  axis : Axis C
  home : V
  first : V → C
  marks : C → List V
  prior : Paint C V
  central : V → Bool
  d : Space V

namespace Recovery
variable {C V : Type} [DecidableEq C] [DecidableEq V] (r : Recovery C V)
def project (v : V) := if r.central v then v else r.home
def arc (e : Edge V) := (r.project e.1,r.project e.2)
def cost (e : Edge V) := fare r.d (r.arc e)
def offered (i : C) := Island.offered r.marks r.prior i
def usable (i : C) (v : V) :=
  r.axis.labels.any (fun j => r.axis.live j && r.axis.before i j && decide (r.project v ∈ r.offered j))
def fee (i : C) (e : Edge V) := if r.usable i e.2 then 0 else r.cost e
def eligible (i : C) (x : V) := r.axis.live i && r.axis.before (r.first x) i
def sys : Color.System C V :=
  ⟨r.axis.labels,r.axis.seed,r.vs,r.home,[r.home],r.eligible,(fun _ => 0),(fun _ => 0)⟩
def stage (i : C) : Slot := ⟨r.axis.rank i,0,0,0⟩
def origin (s : Slot) := (r.axis.labels[s.number]?).getD r.axis.seed
def net (q : Color.Fraction C V) : Layers V :=
  ⟨r.vs,[r.home],r.home,r.axis.labels.map r.stage,
    fun s => q.Y (r.origin s),fun s => q.X (r.origin s),
    fun v => r.axis.rank (r.first v),fun s => r.usable (r.origin s)⟩
def solution (q : Color.Fraction C V) :=
  ((r.net q).best r.cost).1.map (fun i => r.arc (orient i))
def solve (T : Rat) (B : Nat) := (r.sys.route r.fee T B).map r.solution

structure Valid : Prop where
  full : ∀ v, v ∈ r.vs
  clean : r.vs.Nodup
  time : r.axis.Good
  live : ∀ v, r.axis.live (r.first v)=true
  center : r.central r.home=true
  late : r.home ∈ r.marks r.axis.late

variable {r} {i : C} {q : Color.Fraction C V} {T : Rat} {B : Nat}
omit [DecidableEq V] in
theorem Valid.input (h : r.Valid) : r.sys.Data :=
  ⟨h.time.full,h.time.clean,h.full,h.clean,.head _⟩

omit [DecidableEq V] in
theorem Valid.origin (h : r.Valid) (i : C) : r.origin (r.stage i)=i := by
  have k := List.idxOf_lt_length_of_mem (h.time.full i)
  change (r.axis.labels[r.axis.labels.idxOf i]?).getD _=_
  rw [List.getElem?_eq_getElem k,List.getElem_idxOf k];rfl

theorem Valid.balanced (h : r.Valid) (k : r.sys.Directed r.fee T B q) :
    (r.net q).Balanced := by
  let L := r.net q
  have e (s) (m : s ∈ L.slots) : r.stage (r.origin s)=s := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rw [h.origin]
  have ord : L.slots.Pairwise (fun u v => u.number<v.number) :=
    List.pairwise_map.mpr h.time.sorted
  refine ⟨⟨h.full,h.clean,.head _,ord.imp (fun u v => by rw [v] at u;omega),
    ord.imp (fun t => Nat.le_of_lt t),fun s _ v => (k.cap _ v).1,?_,?_,?_,?_⟩,rfl,
    fun s _ => k.balanced _⟩
  · intro s _ x
    obtain ⟨a,b⟩ := k.resp (r.origin s) x
    exact ⟨a,Rat.le_trans b (by unfold Color.System.bound;split <;> grind)⟩
  · intro v
    apply Eq.trans _ (k.complete v)
    unfold Layers.target net
    simp only [sum_map,h.origin]
    rfl
  · intro s m v pos
    have b := (k.resp (r.origin s) v).2
    change 0<q.Y (r.origin s) v at pos
    have t : r.eligible (r.origin s) v=true := by
      by_cases p : r.eligible (r.origin s) v=true
      · exact p
      change q.Y (r.origin s) v ≤ if r.eligible (r.origin s) v then 1 else 0 at b
      rw [ite_eq_right p] at b;grind
    simp only [eligible,Axis.before,Bool.and_eq_true,decide_eq_true_eq] at t
    exact Nat.le_trans t.2 (Nat.le_of_eq (congrArg Slot.number (e s m)))
  · intro s _ S avoid v t
    exact k.rooted (r.origin s) S avoid v t

theorem Valid.quote (h : r.Valid) (q : Color.Fraction C V) :
    sumOn (r.net q).slots ((r.net q).quote r.cost)=r.sys.bill r.fee q := by
  change sumOn (r.axis.labels.map _) _=_
  rw [sum_map]
  apply sumOn_congr
  intro i _
  change pay (Network.complete r.vs) (q.X (r.origin (r.stage i))) (r.fee (r.origin (r.stage i)))=_
  rw [h.origin]
  rfl
end Recovery
end Offline2087
