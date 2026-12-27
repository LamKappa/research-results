import Candidate.Offline2087.Tight

/-! The integration in Appendix D.3 is a finite double sum. Duplicates
in a tree union are removed before checking tightness. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment

variable {V : Type}
structure Segment (V : Type) where
  active : List (Side V)
  dt : Rat
def Segment.lots (a : Segment V) := a.active.map (fun S => Lot.mk S a.dt)
def history (l : List (Segment V)) := l.flatMap Segment.lots
def degree (g : Graph V) (S : Side V) :=
  sumOn g (fun e => if crosses S e then 1 else 0)
def live (vs : List V) (D C : Side V) : Rat := if inside vs C D then 0 else 1

theorem price_load (g : Graph V) (z : List (Lot V)) (c : Edge V → Rat)
    (tight : ∀ e ∈ g, load z e=c e) :
    sumOn g c=sumOn z (fun t => t.amount*degree g t.side) := by
  rw [sumOn_congr g (fun e h => (tight e h).symm)]
  unfold load
  rw [commute g z useOn]
  apply sumOn_congr;intro t _
  unfold degree;rw [←sum_left]
  apply sumOn_congr;intro e _;unfold useOn;split <;> grind

theorem sum_history (l : List (Segment V)) (f : Lot V → Rat) :
    sumOn (history l) f=sumOn l (fun s => sumOn s.active (fun C => f ⟨C,s.dt⟩)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [history,List.flatMap_cons,sum_append,Segment.lots,sum_map]
    exact congrArg (_ + ·) ih

def exposure (vs : List V) (l : List (Segment V)) (D : Side V) :=
  sumOn l (fun s => s.dt*sumOn s.active (live vs D))

theorem exposure_iff (vs : List V) (l : List (Segment V)) (D : Side V) :
    exposure vs l D + debt vs (history l) D = amount (history l) := by
  unfold exposure debt amount
  rw [sum_history,sum_history,←sumOn_add]
  apply sumOn_congr; intro s _
  rw [←sum_left,←sumOn_add]
  apply sumOn_congr;intro v _
  unfold live;dsimp only;split <;> grind

structure Chargeable (vs : List V) (g : Graph V) (D : Side V)
    (l : List (Segment V)) (c : Edge V → Rat) : Prop where
  tight : ∀ e ∈ g, load (history l) e=c e
  nn : ∀ a ∈ l, 0 ≤ a.dt
  degrees : ∀ a ∈ l, sumOn a.active (degree g) ≤ 2*sumOn a.active (live vs D)

theorem charge {vs : List V} {g : Graph V} {D : Side V}
    {l : List (Segment V)} {c : Edge V → Rat} (e : Chargeable vs g D l c) :
    sumOn g c ≤ 2*exposure vs l D := by
  rw [price_load _ _ _ e.tight,sum_history,exposure,←sum_left]
  apply sumOn_mono
  intro s h
  simp only [sum_left]
  have := Rat.mul_le_mul_of_nonneg_left (e.degrees s h) (e.nn s h)
  grind

variable [DecidableEq V] {vs : List V} {o : V} {g : Graph V} {l : List (Segment V)}
    {c : Edge V → Rat} {p : V → Rat} {lam : Rat}

theorem d3 (bill : Chargeable vs g (absent o g) l c)
    (lost : Saturated vs o p (history l) lam (absent o g)) :
    sumOn g c ≤ 2*(amount (history l)-lam*(sumOn vs p-prize vs p o g)) := by
  have t := exposure_iff vs l (absent o g)
  have m : region vs p (absent o g) = sumOn vs p-prize vs p o g := by
    have := missing_prize vs p o g;grind
  rw [lost.2,m] at t
  have := charge bill
  grind

theorem d3_both {b : Graph V} (budget : Budget vs o (history l) p lam)
    (base : Chargeable vs g (absent o g) l c)
    (combo : Chargeable vs (extend g b) (absent o (extend g b)) l c)
    (s₁ : Saturated vs o p (history l) lam (absent o g))
    (s₂ : Saturated vs o p (history l) lam (absent o b)) :
    sumOn g c ≤ 2*(amount (history l)-lam*(sumOn vs p-prize vs p o g)) ∧
    sumOn (extend g b) c ≤ 2*(amount (history l)-lam*(sumOn vs p-prize vs p o (extend g b))) := by
  have h := (closure budget s₁ s₂).1
  rw [←absence_union] at h
  exact ⟨d3 base s₁,d3 combo h⟩

end Offline2087.Quota
