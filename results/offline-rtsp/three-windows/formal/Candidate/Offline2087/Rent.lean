import Candidate.Offline2087.Augment
import Candidate.Offline2087.CostsCells

/-! A discrete realization of the growth cuts. A terminal component
pays from the time it is born to the next terminal merger. -/
namespace Offline2087.Rent
open OnlineRTSP OnlineRTSP.Network Quota

variable {V : Type}
structure Ground (V : Type) where
  d : Space V
  xs : List V
  W : List V
  root : V

structure Payment (V : Type) where
  side : V → Bool
  weight : Rat

def crosses (s : V → Bool) (e : Edge V) := s e.1 ^^ s e.2
def load (l : List (Payment V)) (e : Edge V) :=
  sumOn l (fun s => if crosses s.side e then s.weight else 0)
def total (l : List (Payment V)) := sumOn l Payment.weight
def WithinSet (s t : V → Bool) := ∀ x, s x=true → t x=true
def Touch (s t : V → Bool) := ∃ x, s x=true ∧ t x=true
def Nested (s t : V → Bool) := Touch s t → WithinSet s t ∨ WithinSet t s
def Laminar (l : List (Payment V)) := ∀ s ∈ l, ∀ t ∈ l, Nested s.side t.side

theorem Nested.flip {s t : V → Bool} (h : Nested s t) : Nested t s := by
  rintro ⟨x,m,k⟩
  exact (h ⟨x,k,m⟩).symm

theorem add_load (l r : List (Payment V)) (e : Edge V) :
    load (l++r) e=load l e+load r e := sum_append ..
theorem add_total (l r : List (Payment V)) : total (l++r)=total l+total r := sum_append ..

namespace Ground
variable (a : Ground V)

def near (x : V) := cheapest (a.d.d x) a.root a.W
def distance (x : V) := a.d.d x (a.near x)
def height (x : V) := 2*a.distance x
def cap (e : Edge V) := a.distance e.1+a.distance e.2+fare a.d e
def leg (x : V) (stop t : Rat) := max 0 (min t stop-a.height x)
def consumed (e : Edge V) (t : Rat) := a.leg e.1 (a.cap e) t+a.leg e.2 (a.cap e) t
def room (e : Edge V) (t : Rat) := 2*fare a.d e - a.consumed e t

structure Sound : Prop where
  included : a.W ⊆ a.xs
  root : a.root∈a.W
  clean : a.W.Nodup
  simple : a.xs.Nodup

variable {a}
theorem Sound.nearest (h : a.Sound) (x : V) : a.near x∈a.W := by
  have m : a.near x ∈ a.root::a.W := cheapest_mem ..
  exact (List.mem_cons.mp m).elim (fun u => u.symm ▸ h.root) id

theorem closer (a : Ground V) (x : V) {y : V} (m : y∈a.W) : a.distance x≤a.d.d x y :=
  cheapest_le (a.d.d x) _ _ (.tail _ m)

theorem height_nonneg (a : Ground V) (x : V) : 0≤a.height x := by
  have k : 0≤a.distance x := a.d.pos ..
  unfold height;grind

theorem at_terminal {x : V} (m : x∈a.W) : a.distance x=0 ∧ a.height x=0 := by
  have t := a.closer x m
  rw [a.d.diag] at t
  have k : 0≤a.distance x := a.d.pos ..
  unfold height;grind

theorem Sound.short (h : a.Sound) (x y : V) : a.distance x ≤ a.d.d x y+a.distance y :=
  Rat.le_trans (a.closer x (h.nearest y)) (a.d.tri ..)

theorem separation (a : Ground V) (e : Edge V) :
    a.d.d (a.near e.1) (a.near e.2) ≤ a.cap e := by
  have p := a.d.tri (a.near e.1) e.1 (a.near e.2)
  have q := a.d.tri e.1 e.2 (a.near e.2)
  rw [a.d.symm (a.near e.1) e.1] at p
  unfold cap distance fare;grind

theorem Sound.ends (h : a.Sound) (e : Edge V) :
    a.height e.1 ≤ a.cap e ∧ a.height e.2 ≤ a.cap e := by
  have x := h.short e.1 e.2;have y := h.short e.2 e.1
  rw [a.d.symm e.2 e.1] at y
  unfold cap height fare;grind

theorem initial (a : Ground V) (e : Edge V) : a.room e 0=2*fare a.d e := by
  have := a.height_nonneg e.1;have := a.height_nonneg e.2
  unfold room consumed leg;grind

theorem Sound.free (h : a.Sound) (e : Edge V) (t : Rat) : 0≤a.room e t := by
  have v := h.ends e
  have b : a.cap e+a.cap e-a.height e.1-a.height e.2=2*fare a.d e := by
    unfold cap height;grind
  unfold room consumed leg;grind

variable [DecidableEq V]
variable (a)
def sector (p : Marking V) (k : V) (t : Rat) (x : V) :=
  decide (x ∈ a.xs ∧ a.height x ≤ t ∧ p.label (a.near x)=k)
def event (p : Marking V) (c : Circle.Cell) (k : V) : Payment V :=
  ⟨a.sector p k c.1,(c.2-c.1)/2⟩
def round (p : Marking V) (c : Circle.Cell) := p.free.map (a.event p c)
def cutTimes (t u : Rat) := Circle.cells t u (a.xs.map a.height)
def span (p : Marking V) (t u : Rat) := (a.cutTimes t u).flatMap (a.round p)
def separated (p : Marking V) (u : Rat) :=
  ∀ e, Within a.W e → different p e → u≤fare a.d e
def owner (p : Marking V) (x : V) := p.label (a.near x)
end Ground
end Offline2087.Rent
