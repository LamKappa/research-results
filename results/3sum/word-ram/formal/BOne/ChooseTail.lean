import BOne.TailCheck

/-! Build the complete selected tail map over the selected front.
Its exact array agrees with the assignment used to prove the bound
on the number of expanded matches. -/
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
open BOne.MenuCode
variable {r : (x : X) → TailScheme p m (s x)}
    {i : (x : X) → Fin (tailRows m (s x))}
    {j : (x : X) → Rank.Index p (pointLength m (s x)) 1}

def partialTail {n : ℕ} (D : Seven.Data p m n) : ℕ → TailScheme p m n :=
  Tail.scan (providers T.book (T.Active n) D (Emitter.frontOnly T D))
    (Screen.diff T.book (pointDigits p m n))
    (demand T.book D (Seven.flatten p (tailBits*m) n))
    (Rank.menu p (pointLength m n) 1) (Rank.order p (pointLength m n) 1) (0,0)

def selectedT {n : ℕ} (D : Seven.Data p m n) := partialTail T D (tailRows m n)

theorem tail_eq {n : ℕ} (D : Seven.Data p m n) :
    paintTail (Emitter.frontOnly T D) (selectedT T D) = T.maps D := rfl

theorem tail_check (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (h : Readable B p m s D) (k : FrontMap B p m s (fun x => Emitter.frontOnly T (D x)))
    (large : ∀ x, 100 ≤ level p m (s x))
    (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (r : (x : X) → TailScheme p m (s x)) (i : (x : X) → Fin (tailRows m (s x)))
    (hi : NatFast B (fun x => (i x).val)) (hr : CodesT B p m s r) :
    MenuCode.Checks B p 1 (fun x => pointLength m (s x))
      (twice (Join.work p m s)) (testCost p m s) (fun x => checkTail T (D x) (r x) (i x)) := by
  intro Y E π e j hj
  exact tail_gate T (s:=s ∘ π) (D:=fun y => D (π y))
    (r:=fun y => r (π y)) (i:=fun y => i (π y)) (j:=j)
    big hm (fun y => hn (π y)) (h.pull e) (k.pull e)
    (fun y => large (π y)) (gain.pull e) (hr.pull e) (e.nat hi) hj

theorem tail_schedule (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (h : Readable B p m s D) (k : FrontMap B p m s (fun x => Emitter.frontOnly T (D x)))
    (large : ∀ x, 100 ≤ level p m (s x))
    (gain : Access B s (fun x => Names.gain T.g (b*s x))) :
    MenuCode.Schedule B p 1 (fun x => pointLength m (s x)) (fun x => tailRows m (s x))
      (twice (Join.work p m s)) (testCost p m s) (fun x => partialTail T (D x))
      (fun x i => checkTail T (D x) (partialTail T (D x) i.val) i) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro x i
    unfold partialTail
    rw [Tail.scan,dite_eq_left i.isLt]
    rfl
  · intro Y E π e i hi r
    exact tail_check T (s:=s ∘ π) (D:=fun y => D (π y)) big hm (fun y => hn (π y))
      (h.pull e) (k.pull e) (fun y => large (π y)) (gain.pull e)
      (fun y => partialTail T (D (π y)) (i y).val) i hi r

def tailSpace (p m : ℕ) (s : X → ℕ) :=
  jobSpace (twice (Join.work p m s)) (fun x => tailRows m (s x))

theorem select_tail (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (h : Readable B p m s D) (k : FrontMap B p m s (fun x => Emitter.frontOnly T (D x)))
    (large : ∀ x, 100 ≤ level p m (s x))
    (gain : Access B s (fun x => Names.gain T.g (b*s x))) :
    Paid B (tailSpace p m s) (testCost p m s) (M:=fun x => tailRows m (s x))
      (fun x => MenuCode.table (selectedT T (D x))) :=
  (tail_schedule T big hm hn h k large gain).run (point_width m h.length) (h.length.left (tailBits*m))

end BOne.Emitter
