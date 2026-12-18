import RP.SF85.Quoted
import RP.SF85.Ordered
namespace R85
open Finset Net
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P : Finset E} {h : History E}
  [QCode V] [QCode D] [QCode E] [Fintype E] {m : Setup} {es : List E}

omit [DecidableEq D] [QCode V] [QCode D] [QCode E] [Fintype E] in
theorem resident (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) : Nonempty D := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨d,hd⟩ := Net.activeD_nonempty hh hi
  exact ⟨d⟩

def Setup.propose (m : Setup) (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) :
    Workshop E D :=
  letI := resident hh hp
  Parcel.output g P h m (Parcel.first D) (g.counter P h hp).tol

def Setup.estimate (m : Setup) (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) : Prop :=
  letI := resident hh hp
  Parcel.Pointwise g P h hp m

omit [QCode E] in
theorem Setup.legal (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (he : m.estimate hh hp) : g.Compares P h hp (m.propose hh hp) :=
  letI := resident hh hp
  Parcel.applies hh hp m he

def Setup.tested (m : Setup) (g : Net V E D) (es : List E) : Prop :=
  ∀ P,∀ hh : g.Progress P g.cost (g.ordinary es P),∀ hp,m.estimate hh hp

def Setup.market (m : Setup) (g : Net V E D) (es : List E) : Front E D :=
  fun P => if ok : g.possible ∧ ∀ i,i ∈ es then
    let hh := g.ordinary_spec ok.1 es ok.2 P
    Net.book (Track.upper g hh) (m.propose hh)
  else Sale.exportBook ∅ [] 1

theorem Setup.market_eq (m : Setup) (hg : g.possible) (hall : ∀ i,i ∈ es) :
    m.market g es = g.ordered es (fun P => Track.upper g (g.ordinary_spec hg es hall P))
        (fun P => m.propose (g.ordinary_spec hg es hall P)) := by
  funext P
  rw [market,dite_eq_left (And.intro hg hall)]
  rfl

theorem Setup.tested.works (he : m.tested g es) (hg : g.possible) (hall : ∀ i,i ∈ es) :
    Front.Valid (m.market g es) g es := by
  rw [m.market_eq hg hall]
  exact g.ordered_valid es hg hall _ _ (fun P hp => Setup.legal _ hp (he P _ hp))

theorem Setup.consequence (he : m.tested g es) (hg : g.possible) (hall : ∀ i,i ∈ es) :
    let Q := m.market g es
    let z := (Front.randomized Q g es).totalRandom g es
    (∀ H, g.serves H → LP.projection Q g es (paidBits H)) ∧
    (∃ H, (Front.deterministic Q g es).solvesWith g es = some H ∧
      g.serves H ∧ g.forest H ∧ g.opt ∅ ∈ LP.costs Q g es ∧ g.opt ∅ ≤ g.bill H ∧
      ∀ c ∈ LP.costs Q g es, g.bill H ≤ (3377/2000)*c) ∧
    z.always (fun x => ∃ H, x = some H ∧ g.serves H ∧ g.forest H) ∧
    z.mean (fun x => g.bill (x.getD ∅)) ≤ (3377/2000)*g.opt ∅ := by
  have hb := he.works hg hall
  exact ⟨fun _ h => LP.all_integers hall hb h,LP.all_points hg hall hb,
    Front.random_delivery _ _ _ hg hall hb⟩
end
end R85
