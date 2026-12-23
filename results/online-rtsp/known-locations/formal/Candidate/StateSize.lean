import Candidate.VisitReplay
import Candidate.Attended
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}
variable {a0 : Station V} {stations rest : List (Station V)}
    {parts : V → List V} {home x y : V} {trace : List (Output V)}

def StepFactor (k : Nat) :=
  ∀ {Y : Type} [DecidableEq Y] {D : Space Y} {P S I : List Y} {o : Y}
    {g : Book} {π : Y → Rat} {t R b H r : Rat} {M : Nat},
    Scale D P M → ClosedBook g → Refill.Standing P S I o →
    Current R b H r (Refill.quote D P o I π t) → width R≤M → width r≤M → ∀ flat : Bool,
    Increase k M t b H (allot g D P o π flat I t R b H r)

theorem sufficient_factor : ∃ k, StepFactor k := by
  refine ⟨groupUnits,?_⟩
  intro Y inst D P S I o g π t R b H r M scale f st cur w1 w2 mode
  exact scale.allotted f st cur w1 w2 mode

variable {k : Nat}

theorem Qualified.increase (factor : StepFactor k) (data : Qualified pool vs a0 R b H)
    (metric : Scale d pool M) (f : ClosedBook g)
    (h : width R≤M) (t : width a0.2.2.1≤M) (π : V → Rat) (time : Rat) (m : Bool) :
    Increase k M time b H (bare g d pool π a0 m time R b H) := by
  rw [bare];split
  · rename_i pos
    exact factor metric f data.jobs (data.current pos d π time) h t m
  · constructor <;> exact Nat.le_add_right _ _

omit [DecidableEq V] in
theorem step_shift {q : Refill.Episode V} (w : Increase n M T b H out)
    (edge : width T ≤ width time+M+1) (nn : 100≤M)
    (late : width q.1≤width out.1.1+M+1) :
    Increase (n+5) M time b H (q,out.2) := by
  obtain ⟨x,y,z⟩ := w
  constructor
  · change width q.1≤_;rw [Nat.add_mul];omega
  · refine Nat.le_trans y ?_;rw [Nat.add_mul];omega
  · refine Nat.le_trans z ?_;rw [Nat.add_mul];omega

theorem Qualified.handle_size (factor : StepFactor k) (data : Qualified pool vs a0 R b H)
    (metric : Scale d pool M) (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (h : width R≤M) (t : width a0.2.2.1≤M) (π : V → Rat) (time : Rat)
    (m : Bool) (edge : width (d.d x a0.1)≤M) :
    Increase (k+5) M time b H (handle g d pool π a0 m (time+d.d x a0.1) R b H) := by
  let y := time+d.d x a0.1
  have w := data.increase factor metric f h t π y m
  have j := metric.padded data.jobs (data.bare_visit f strict π y m)
  have bound : width y≤width time+M+1 :=
    Nat.le_trans (width_add ..) (Nat.succ_le_succ (Nat.add_le_add_left edge _))
  exact step_shift (q:=settleArea d a0.1 π a0.2.2.2 (bare g d pool π a0 m y R b H).1)
    w bound metric.large j

def capBasis (M : Nat) (l : List (Station V)) :=
  ∀ u v, l=u++v → width (sizeOfList v)≤M

def ScaledList (d : Space V) (pool : List V) (l : List (Station V)) (M : Nat) :=
  Scale d pool M ∧ (∀ x y, width (d.d x y) ≤ M) ∧ capBasis M l ∧
  (∀ a ∈ l, width a.2.2.1≤M)

theorem ScaledList.tail (k : ScaledList d pool (a0::stations) M) :
    ScaledList d pool stations M := by
  refine ⟨k.1,k.2.1,fun u v h => ?_,fun a e => k.2.2.2 a (.tail _ e)⟩
  exact k.2.2.1 (a0::u) v (by rw [h,List.cons_append])

theorem ScaledList.step (factor : StepFactor k) (s0 : ScaledList d pool (a0::stations) M)
    (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (a : Qualified pool vs a0 (sizeOfList (a0::stations)) b H)
    (π : V → Rat) (x : V) (time : Rat) (m : Bool) :
    Increase (k+5) M time b H
      (handle g d pool π a0 m (time+d.d x a0.1) (sizeOfList (a0::stations)) b H) :=
  a.handle_size factor s0.1 f strict (s0.2.2.1 [] _ rfl) (s0.2.2.2 _ (.head _)) π time m (s0.2.1 ..)

end OnlineRTSP.Listing

