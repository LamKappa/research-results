import Candidate.Offline2087.IncomeF
import Candidate.Offline2087.MainGraph
import Candidate.Offline2087.WholeUnit

namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Channel Offer Quota Island

open Tail (a z cap)
variable {C V : Type} [DecidableEq C] [DecidableEq V] {b : Town C V}
    {q : Color.Fraction C V} {t : Circle.Cell} {u : Tape V} {i j : ArcId V}
    {x y : V} {r : Entry V} {K : Nat}


def limit := z*z/cap
theorem cap_pos : 0<cap := by decide +kernel
theorem limit_nn : 0≤limit := by decide +kernel

variable (b q)
def total (x : Entry V) :=
  quoteRow (b.data q) b.setup (b.rotation q) x + penalty b x.2.1 / cap
def pick := cheapest (total b q)
    (beginAt (b.L q) (b.data q) (b.rotation q))
    (enumerateRows (b.L q) (b.data q) (b.rotation q))

def perform (x : Entry V) : Report V :=
  let f := b.data q
  let board := f.assign (candidate f x)
  let o := f.offsets (b.rotation q) x
  let w := f.perform b.setup (f.invoice b.setup board o)
  (x,w,f.output b.d board o w,f.finalPairs b.d board o w)
def record := perform b q (pick b q)
def forest := (record b q).1.2.1
def debt := penalty b (forest b q)
def shifted := Orbit.rotate (b.extent q) (Circle.mid (record b q).1.1) (b.visits q)
def pre := Pre.ride b.axis b.anchor (shifted b q) (record b q).2.1
def kept := (record b q).2.2.1
def pairs := (record b q).2.2.2
def residual := kept b q ++ pairs b q ++ (b.tree ++ b.tree)

variable {b q}

theorem base_cost (h : b.Ready) (k : b.sys.Valid q) (big : 36/25<b.extent q) :
    let f := b.data q
    pick b q ∈ enumerateRows (b.L q) f (b.rotation q) ∧
    total b q (pick b q) ≤ f.phaseCap+limit := by
  let f := b.data q
  have c := h.timed k
  have n : 0<b.extent q := by grind
  have ab := Channel.genuine_table c.toGood (c.windows big) (Layers.related ..)
    (R:=b.rotation q) (fun x => Orbit.dial_ok (h.circle k n) (h.all k x)) n (metric:=b.d) rfl
  let μ := (f.phases (b.rotation q) n).combine (choices c.toGood (b.rotation q) (b.extent q))
  have t : μ.avg (quoteRow f b.setup (b.rotation q)) ≤ f.phaseCap :=
    (c.windows big).expected ab.joint
  have q₀ : μ.avg (fun x => penalty b x.2.1)≤Tail.z*Tail.z := expectation h k big ab
  have e := begin_mem c.toGood (f:=f) n (b.rotation q)
  obtain ⟨m,u⟩ := μ.rep (total b q) (x:=beginAt (b.L q) f (b.rotation q)) e
  refine ⟨m,Rat.le_trans u ?_⟩
  have div : μ.avg (fun x => penalty b x.2.1/cap) ≤ limit := by
    simp only [limit,Rat.div_def,Mix.scale]
    exact Rat.mul_le_mul_of_nonneg_right q₀ (Rat.le_of_lt (Rat.inv_pos.mpr cap_pos))
  unfold total
  rw [μ.add]
  exact Rat.le_trans (Rat.add_le_add_right.mpr t) (Rat.add_le_add_left.mpr div)

attribute [local irreducible] pick
set_option maxHeartbeats 600000 in
theorem report (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    (record b q).1 ∈ enumerateRows (b.L q) (b.data q) (b.rotation q) ∧
    parity (kept b q++pairs b q) b.sys.root b.sys.root ∧
    sumOn (kept b q++pairs b q) (fare b.d)+debt b q/cap ≤ cap+b.price+limit ∧
    ∀ j<3, via b.d (b.setup.root j) (b.setup.root j)
      (Offer.Flow.tourList (record b q).2.1 j) ≤ Offer.Flow.due b.D b.price j := by
  let x := pick b q
  let f := b.data q
  have c := h.timed v
  have n : 0<b.extent q := by grind
  have a := Channel.genuine_table c.toGood (c.windows big) (Layers.related ..)
    (R:=b.rotation q) (fun x => Orbit.dial_ok (h.circle v n) (h.all v x)) n (metric:=b.d) rfl
  obtain ⟨m,t⟩ := base_cost h v big
  have valid : (f.assign (candidate f x)).Sound := (a.arcs x m).2.2
  have k := c.windows big
  have ready := Offer.Flow.earn_all k (h.windows q) h.full valid rfl rfl (f.offsets (b.rotation q) x)
  have bill := k.performance h.full (h.windows q).metric h.bridge valid rfl rfl _ ready.1
  refine ⟨m,bill.2.1,?_,ready.2⟩
  let actual := sumOn (kept b q++pairs b q) (fare b.d)
  have p : actual ≤ 1/2-Tail.U+b.price+quoteRow f b.setup (b.rotation q) x := bill.2.2
  change quoteRow f b.setup (b.rotation q) x+debt b q/cap ≤ f.phaseCap+limit at t
  have base : actual+debt b q/cap-limit ≤ 1/2-Tail.U+b.price+f.phaseCap := by grind
  have z := k.height (c.static h.bridge).2.2.2.1 k.cheap (P:=b.price) base
  change actual+debt b q/cap ≤ _
  grind
end Offline2087.Follow
