import Candidate.RemainingJobs
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {vs : List V} {pending : V → Bool} {B q : Rat}

variable {left : V → List V} {done : List V} {id0 : Nat}

variable {c : Cell} {J : Nat}


def reportAt (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (done : List V) (left : V → List V) :=
  balanceBook d pool se t o (activePoints d pool se t o done) left

def resumeAt (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (done line : List V) (J : Nat) :=
  reconnect d (activePoints d pool se t o done) o line J

def timedLaunch (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (done line : List V) (J : Nat) (left : V → List V) (c : Cell) (time : Rat) :=
  fromReturn (reportAt d pool se t o done left) c (via d o o line)
    (via d o o (resumeAt d pool se t o done line J)) time

structure Returned (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (done line : List V) (left : V → List V) (c : Cell) (time : Rat) : Prop where
  stock : Outstanding d pool se t o done left
  near : Near d (backbone d pool se t o) o line
  unit : totalPrice d pool se t=1
  small : via d o o line ≤ 45/100
  start : 1-basis c.target ≤ time
  paid : time-(1-basis c.target)+oldSum d se t o left ≤ 3/2
  lo : 0 ≤ proportion c.target
  hi : proportion c.target ≤ 1/5

theorem Returned.good (m : Returned d pool se t o done line left c time)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (all : ∀ v, v ∈ pool) :
    let A := timedLaunch d pool se t o done line J left c time
    let X := activePoints d pool se t o done
    let u := reportAt d pool se t o done left
    A.Legal ∧ A.length ≤ A.x-A.y ∧ 0 ≤ A.length ∧ A.length ≤ A.x ∧
    A.masses=vectorize u u.mu ∧ A.remain=vectorize u u.residual ∧
    A.work=oldSum d se t o left ∧ Bounds u ∧ Near d X o (resumeAt d pool se t o done line J) := by
  have short := m.stock.shortened h
  have right := m.stock.paid h all m.unit
  have sub : activePoints d pool se t o done ⊆ backbone d pool se t o := active_subset ..
  obtain ⟨a,b,_⟩ := h.todos done
  obtain ⟨n,lo,hi⟩ := h.relink m.near sub a b
  have cap := balance_sound h all m.unit sub short
  have p := m.paid
  rw [←right] at p
  obtain ⟨birth,fee⟩ := from_legal cap lo hi m.start p
  exact ⟨birth,fee,lo,hi,rfl,rfl,right,cap,n⟩

def arrivalPlan (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (done line : List V) (left : V → List V) (c : Cell) (r : V → Rat) (time : Rat) (J : Nat) :=
  let A := timedLaunch d pool se t o done line J left c time
  (resumeAt d pool se t o done line J,
    settled d pool se s t o done A r time left (2*sparseFactor J) (scale_nonnegative J))

theorem Returned.early (m : Returned d pool se t o done line left c time)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (unseen : ∃ v ∈ pool, time < r v)
    (finished : ∀ v ∈ done, r v ≤ time)
    (first : let A := timedLaunch d pool se t o done line J left c time
      FirstTour A (delta C A.x) (errorLimit C) (overrun (outward d se t o p) A.x)) :
    let A := timedLaunch d pool se t o done line J left c time
    Supported d pool se s t o done A r time left C (2*sparseFactor J) (scale_nonnegative J) := by
  obtain ⟨l,k,_⟩ := m.good h all
  exact h.supported all clock pos unseen finished (m.stock.shortened h) m.stock.stock
    m.near m.unit m.small _ l rfl (from_tick ..) m.lo m.hi k first

end OnlineRTSP.Geo
