import BOne.TrialPair
import BOne.Quotient

/-! Complete integer trial score using a charged scan of the
rectangular transform. The two smaller frequency tables stay live
through all batches. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}
open BOne.Screen BOne.Flag
variable {J b : ℕ} (T : Certificate p m J b)
    {t : X → ℕ}

def rangeScore (p m : ℕ) := volume scoreBits (Seven.length p m)
def batchWords (p m : ℕ) [Fact p.Prime] (a c : X → ℕ) (x : X) :=
  let s := fun y => a y + c y
  Tile.capacity (rangeScore p m) c x + sourceSpace p m s x + sourceSpace p m s x
def batchTicks (T : Certificate p m J b) (a c : X → ℕ) (x : X) :=
  let s := fun y => a y + c y
  sourceTime p m s x + (sourceTime p m s x +
    Tile.price (Score.Column T.L) (ScoreRow p m) (rangeScore p m) a c x)

theorem allowed (big : 400000000 ≤ digits p) :
    Fintype.card (Score.Column T.L) ≤ rangeScore p m ∧
      Fintype.card (ScoreRow p m) ≤ rangeScore p m :=
  ⟨(T.column_size big).trans (volume_mono _ (by decide)),score_size big m⟩

theorem column_pos : Nonempty (Score.Column T.L) :=
  ⟨(0,⟨0,fun _ => false⟩)⟩

theorem row_pos (p m : ℕ) : Nonempty (ScoreRow p m) :=
  ⟨((0,0),(fun _ => ⟨0,Nat.succ_pos _⟩,fun _ => ⟨0,Nat.succ_pos _⟩))⟩

variable (V : T.scoreData)
    {a c : X → ℕ}
    {D : (x : X) → Seven.Data p m (a x+c x)}
    {P : (x : X) → Certificate.Dye p m (a x+c x)}

def numerator (V : T.scoreData) (a c : X → ℕ)
    (D : (x : X) → Seven.Data p m (a x+c x)) (P : (x : X) → Certificate.Dye p m (a x+c x))
    (t : X → ℕ) (x : X) :=
  V.total (a x) (c x) (T.Active _) (D x) (P x) (frontClip p m _ (t x))

theorem trial (big : 400000000 ≤ digits p)
    (w : Width B a) (l : Width B c) (n : NatFast B t)
    (h : Readable B p m (fun x => a x+c x) D) (k : FrontMap B p m (fun x => a x+c x) P)
    (gain : Access B (fun x => a x+c x) (fun x => Names.gain T.g (b*(a x+c x)))) :
    Scalar B (batchWords p m a c) (batchTicks T a c) (numerator T V a c D P t) := by
  have hw : NatFast B (Tile.capacity (rangeScore p m) c) :=
    (NatFast.const _ 7).mul (l.capacity _)
  have feed : Access B (fun x => a x+c x) (fun x => Score.intFeed T.book (D x) (P x) (frontClip p m _ (t x)) (T.Active _)) := feed_read T h k n gain
  refine from_pair V.integral (W:=Tile.capacity (rangeScore p m) c)
    (R:=Tile.price (Score.Column T.L) (ScoreRow p m) (rangeScore p m) a c)
    h k n hw ?_
  intro Y G π e v
  have : Nonempty (Score.Column T.L) := column_pos T
  have : Nonempty (ScoreRow p m) := row_pos p m
  obtain ⟨ha,hu⟩ := allowed T big
  exact Tile.paid_dot V.matrix ha hu (w.pull e) (l.pull e) (feed.pull e) v

theorem denominator (w : Width B s) :
    NatFast B (fun x => V.factor (s x)) :=
  ((w.capacity V.integral.u).mul (w.capacity V.integral.u)).mul (w.capacity V.scale)

theorem divide_trial (big : 400000000 ≤ digits p)
    (w : Width B a) (l : Width B c) (n : NatFast B t)
    (h : Readable B p m (fun x => a x+c x) D) (k : FrontMap B p m (fun x => a x+c x) P)
    (gain : Access B (fun x => a x+c x) (fun x => Names.gain T.g (b*(a x+c x)))) :
    Scalar B (fun x => 1+batchWords p m a c x) (fun x => batchTicks T a c x+1)
      (fun x => numerator T V a c D P t x / (V.factor (a x+c x):ℤ)) := by
  have v := trial T V big w l n h k gain
  refine v.map (NatFast.const B 1) ?_
  intro Y G π e r Z H ρ u i hi
  exact Layer.ediv (r u i hi) ((e.chain u).nat (denominator T V h.length))

end BOne.Emitter
