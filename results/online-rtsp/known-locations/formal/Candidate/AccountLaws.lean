import Candidate.ConfirmCheck
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

def menu (m : Dock V) (r : V→Rat) :=
  Geo.current m.d m.pool m.seeds m.late m.o m.done r m.time m.left
    (Geo.actualTable m.d m.pool m.seeds m.early m.late m.o r m.time m.left)

def paidArc (m : Dock V) (r : V→Rat) :=
  Geo.offerHere m.d m.pool m.seeds m.early m.late m.o r m.time m.left

def tariff (m : Dock V) := Geo.register m.choice.2.2

structure Certified (m : Dock V) (r : V→Rat) (C : Rat)  : Prop extends Starts m r C where
  book : Bounds m.groups
  early : Geo.Early m.d m.groups m.X m.o (Geo.remotes m.d m.pool m.seeds m.late m.o r m.time)
    (m.menu r) m.launch C m.choice
  delayEq : m.delay=Geo.delayCost m.d m.launch m.groups.clients m.choice
  cash : m.launch.Legal
  mass : m.launch.masses=vectorize m.groups m.groups.mu
  balance : m.launch.remain=vectorize m.groups m.groups.residual
  price : ∀ x∈m.X, Geo.house m.d m.seeds m.late x=none →
    m.tariff.old x=0 ∧ m.tariff.reserve x=0
  forest : ∀ x∈m.X, (Geo.house m.d m.seeds m.late x).isSome=true → ∀ k∈Route.shares,
    Geo.Paid m.d x (m.rings x) (Geo.laterThan r m.time) (Route.fraction k) (m.paidArc r x k) ∧
    (m.menu r x).bill k=(m.paidArc r x k).1

theorem Certified.pay (h : Certified m r C) : Payable m.launch m.offer m.delay := by
  rw [h.delayEq];exact h.early.funded

theorem Certified.bid (h : Certified m r C) (a : x∈m.X) :
    Route.Tariff.PriceOK (m.menu r x) ((true,x)∈Route.placements m.choice.2.1)
      (m.tariff.old x) (m.tariff.reserve x) :=
  h.early.pick.law (Geo.offerAt m.choice.2.2 x) (Geo.entry_belongs (h.metric.todos m.done).1 h.early.pick.orders a)

theorem residual_eq (m : Dock V) :
    m.groups.residual=Geo.residueAt m.d m.seeds m.late m.X m.left := Geo.fixed_remaining ..

theorem tariff_length (m : Dock V) (r : V→Rat) (a : x∈m.X) :
    m.groups.residual x=via m.d x x (m.rings x) ∧
    (m.menu r x).trip=via m.d x x (m.rings x) := by
  rw [residual_eq]
  have e : Geo.residueAt m.d m.seeds m.late m.X m.left x=via m.d x x (m.rings x) := by
    unfold Geo.residueAt rings Geo.collectLeft
    simp only [a,true_and];split
    · rfl
    · rw [via_nil,m.d.diag]
  exact ⟨e,e⟩

theorem Certified.old_off (h : Certified m r C) (b : x∉m.P) :
    m.tariff.old x=2*m.groups.residual x/3 ∧ m.tariff.reserve x=0 := by
  by_cases k : x∈m.X
  · have p := (h.bid k).2 (mt (h.toStarts.appointments.on1 x).mpr b)
    obtain ⟨y,u⟩ := tariff_length m r k
    rw [y,←u];exact p
  · have p := Geo.missing_quota h.early.pick.orders k
    rw [residual_eq];simp [Geo.residueAt,k,p,tariff,Geo.register];grind

end OnlineRTSP.Advance.Dock

