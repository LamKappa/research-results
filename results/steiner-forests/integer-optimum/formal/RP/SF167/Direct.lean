import RP.SF167.Quoted
import RP.SF167.TrackStage
namespace R67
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

namespace Parcel
open Pricing
variable [Nonempty D] (T : Price.Atlas)

def Pointwise (g : Net V E D) (P : Finset E) (h : History E)
    (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) (m : Setup) : Prop :=
  ∀ F,g.Minimal P F → ∀ A q K L,g.Groups P h A q (Net.realIds V (P ∪ F)) K L →
    ∃ w, (∀ i, 0 ≤ w i ∧ w i ≤ refundCap*g.publicTime P h i) ∧ removal g P F w ∧
    ∀ s (hs : announced g P h s), rankSearch g P h hp s = none →
      Rejection g P h m (first D) s (desk g P h hp).tol →
        Nonempty ((spread hh (first D)).panel.Pays hh T hs F w L)

def output (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (m : Setup) : Search E D :=
  (spread hh (first D)).panel.serve hh T (dualTest g P h hp m (first D))

theorem applies (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) (m : Setup)
    (he : Pointwise T g P h hh hp m) : g.Compares P h hp (output T hh hp m) := by
  apply Pricing.Panel.correct
  refine ⟨fun _ _ _ => success hh _,?_⟩
  intro F hf A q K L hL
  obtain ⟨w,hw,hr,h₁⟩ := he F hf A q K L hL
  refine ⟨w,hw,hr,?_⟩
  intro s hs hx
  have ha := rejected hh (first D) hs hx
  exact h₁ s hs ha.1 ha.2

end Parcel
variable (T : Price.Atlas)

def Setup.propose (m : Setup) (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) :
    Pricing.Search E D :=
  letI := resident hh hp
  Parcel.output T hh hp m

def Setup.estimate (m : Setup) (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) : Prop :=
  letI := resident hh hp
  Parcel.Pointwise T g P h hh hp m

theorem Setup.legal (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (he : m.estimate T hh hp) : g.Compares P h hp (m.propose T hh hp) :=
  letI := resident hh hp
  Parcel.applies T hh hp m he

def Setup.tested (m : Setup) (g : Net V E D) (es : List E) : Prop :=
  ∀ P,∀ hh : g.Progress P g.cost (g.ordinary es P),∀ hp,m.estimate T hh hp

def Setup.market (m : Setup) (g : Net V E D) (es : List E) : Front E D :=
  fun P => if ok : g.possible ∧ ∀ i,i ∈ es then
    let hh := g.ordinary_spec ok.1 es ok.2 P
    Net.book (Track.upper g hh) (m.propose T hh)
  else Pricing.book ∅ [] 1

theorem Setup.market_eq (m : Setup) (hg : g.possible) (hall : ∀ i,i ∈ es) :
    m.market T g es = g.ordered es (fun P => Track.upper g (g.ordinary_spec hg es hall P))
        (fun P => m.propose T (g.ordinary_spec hg es hall P)) := by
  funext P
  rw [market,dite_eq_left (And.intro hg hall)]
  rfl

theorem Setup.tested.works (he : m.tested T g es) (hg : g.possible) (hall : ∀ i,i ∈ es) :
    Front.Valid (m.market T g es) g es := by
  rw [m.market_eq T hg hall]
  exact g.ordered_valid es hg hall _ _ (fun P hp => Setup.legal T _ hp (he P _ hp))

theorem Setup.consequence (he : m.tested T g es) (hg : g.possible) (hall : ∀ i,i ∈ es) :
    let Q := m.market T g es
    let z := (Front.randomized Q g es).totalRandom g es
    (∀ H, g.serves H → LP.projection Q g es (paidBits H)) ∧
    (∃ H, (Front.deterministic Q g es).solvesWith g es = some H ∧
      g.serves H ∧ g.forest H ∧ g.opt ∅ ∈ LP.costs Q g es ∧ g.opt ∅ ≤ g.bill H ∧
      ∀ c ∈ LP.costs Q g es, g.bill H ≤ (33567/20000)*c) ∧
    z.always (fun x => ∃ H, x = some H ∧ g.serves H ∧ g.forest H) ∧
    z.mean (fun x => g.bill (x.getD ∅)) ≤ (33567/20000)*g.opt ∅ := by
  have hb := Setup.tested.works T he hg hall
  exact ⟨fun _ h => LP.all_integers hall hb h,LP.all_points hg hall hb,
    Front.random_delivery _ _ _ hg hall hb⟩
end
end R67
