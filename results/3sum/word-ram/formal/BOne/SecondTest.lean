import BOne.TrialPriceX
import BOne.AlignCost

/-! A complete second front score for every proposed row and
every prefix. The tested rows are inputs to two explicit short-word
maps. The uniform menu implementation is accounted for separately. -/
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

abbrev choices (p m s : ℕ) := Rank.Index p (positionLength m s+1) 2
abbrev Scheme (p m s : ℕ) := Fin (colorBits*m*s) → choices p m s
def paintFront {s : ℕ} (r : Scheme p m s) : Certificate.Dye p m s :=
  Screen.paint (siteDigits p m s) (Seven.flatten p (colorBits*m) s)
    (Rank.menu p (positionLength m s+1) 2) r 0

def contest {s : ℕ} (D : Seven.Data p m s) :=
  Screen.tests T.book T.closed D (Seven.flatten p (colorBits*m) s)
def evaluator (p m s : ℕ) [Fact p.Prime] :=
  Menu.tests (siteDigits p m s) (Rank.menu p (positionLength m s+1) 2)

def scoreX {s : ℕ} (D : Seven.Data p m s) (r : Scheme p m s) (t : ℕ) :=
  ((contest T D).supply (evaluator p m s) r t).card
def scoreY {s : ℕ} (D : Seven.Data p m s) (r : Scheme p m s) (t : ℕ) :=
  ((contest T D).kept (evaluator p m s) r t).card

def testSpace (p m : ℕ) (s : X → ℕ) (x : X) := level p m (s x)^(memBits+1)
def testCost (p m : ℕ) (s : X → ℕ) (x : X) := level p m (s x)^(timeBits+1)

variable {u : X → ℕ} {r : (x : X) → Scheme p m (s x)}
  (V : T.scoreData)

include V in
theorem supply_by_dot (big : 400000000 ≤ digits p)
    (n : NatFast B t) (h : Readable B p m s D)
    (k : FrontMap B p m s (fun x => paintFront (r x)))
    (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (st : ∀ x, s x = scoreBits * u x) (large : ∀ x, 100 ≤ level p m (s x)) :
    Scalar B (testSpace p m s) (testCost p m s)
      (fun x => (scoreX T (D x) (r x) (t x):ℤ)) := by
  let a := fun x => takeBits * u x
  let c := fun x => leaveBits * u x
  have eq : s = fun x => a x+c x :=
    funext fun x => (st x).trans (split_powers 0 (u x)).2.2.symm
  have w := Plan.get_copies h.length (by decide : 0 < scoreBits) st
  subst s
  have v := divide_trial T V big (w.left takeBits) (w.left leaveBits) n h k gain
  refine (v.enlarge (W:=testSpace p m (fun x => a x+c x))
    (L:=testCost p m (fun x => a x+c x))
    (fun x => (price T big (a:=a) (c:=c) x (u x) rfl rfl (large x)).1)
    (fun x => (price T big (a:=a) (c:=c) x (u x) rfl rfl (large x)).2)).replace ?_
  intro x j
  exact V.count (a:=a x) (c:=c x) (T.Active (a x+c x)) (D x) T.closed (siteDigits p m _)
    (Seven.flatten p (colorBits*m) _) (Rank.menu p _ 2) (r x) (t x) 0

end BOne.Emitter
