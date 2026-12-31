import BOne.PaintAccess
import BOne.ScoreInputs

/-! Paid projection to an arbitrary number of front or tail digits.
Digits beyond the prefix are zero-filled in their actual positions. -/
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

def cropMap (p d s t : ℕ) := Menu.initials (Seven.flatten p d s) t

variable {t : X → ℕ}

theorem initials {d : ℕ} {v : (x : X) → Fin (s x) → Rank.Dig p d}
    (n : NatFast B s) (w : NatFast B t) (h : Series B v) :
    Series B (N:=s) (fun x => cropMap p d (s x) (t x) (v x)) := by
  have f := Window.join_series n h
  refine Window.split_series (d:=d) n (v:=fun x => clip (t x) (Seven.flatten p d _ (v x))) ?_
  constructor
  intro Y E π e j hj
  have k : Tests E (fun y => (j y).val < t (π y)) := hj.lt (e.nat w)
  exact Static.ite k (f.get e j hj) (Static.const E 0)

def frontClip (p m s t : ℕ) := cropMap p (colorBits*m) s t
def lastClip (p m s t : ℕ) := cropMap p (tailBits*m) s t

theorem int_branch {R : X → Prop} [DecidablePred R]
    (h : Tests B R) : Ram.Fast B (fun x => if R x then 1 else 0) :=
  Ram.Fast.ite h (.const _ 1) (.const _ 0)

abbrev Low (p m : ℕ) := E p m × U p m

theorem source_read (h : Readable B p m s D) (k : FrontMap B p m s P)
    (w : NatFast B t) :
    BiRead B s s (fun x => Score.fromLeft (D x) (P x) (frontClip p m (s x) (t x))) ∧
    BiRead B s s (fun x => Score.fromRight (D x) (P x) (frontClip p m (s x) (t x))) := by
  have both : ∀ ⦃Y : Type⦄ ⦃G : Context Y⦄ ⦃π : Y → X⦄, Embeds G B π →
      ∀ (i : (y : Y) → Fin (s (π y)) → H p m) (j : (y : Y) → Fin (s (π y)) → Low p m),
      Series G i → Series G j →
      Ram.Fast G (fun y => Score.fromLeft (D (π y)) (P (π y)) (frontClip p m _ (t (π y))) (i y) (j y)) ∧
      Ram.Fast G (fun y => Score.fromRight (D (π y)) (P (π y)) (frontClip p m _ (t (π y))) (i y) (j y)) := by
    intro Y G π e i j hi hj
    let z := fun y => (i y,fun l => (j y l).1)
    obtain ⟨a,b,_⟩ := color_at (z:=z) (h.pull e) (k.pull e) hi (hj.map Prod.fst)
    have n := h.length.pull e
    have f := initials n.read (e.nat w) a
    have g := initials n.read (e.nat w) b
    have u := hj.map Prod.snd
    have v := initials n.read (e.nat w) u
    exact ⟨int_branch (Series.equal n f v),int_branch (Series.equal n g u)⟩
  exact ⟨fun ⦃_ _ _⦄ e i j a b => (both e i j a b).1,fun ⦃_ _ _⦄ e i j a b => (both e i j a b).2⟩

end BOne.Emitter
