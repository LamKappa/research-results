import BOne.TestCandidate

/-! The actual front scan. The chosen sequence agrees with the
same first-match scan used for the subsequent occupancy bounds. -/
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
variable {r : (x : X) → Scheme p m (s x)}
    {i : (x : X) → Fin (frontRows m (s x))}
    {j : (x : X) → choices p m (s x)}
    {u : X → ℕ} (V : T.scoreData)

def partialFront {n : ℕ} (D : Seven.Data p m n) : ℕ → Scheme p m n :=
  (contest T D).scan (evaluator p m n) (Rank.order p (frontDim m n) 2) (0,0)

def selectedF {n : ℕ} (D : Seven.Data p m n) := partialFront T D (frontRows m n)

def frontOnly {n : ℕ} (D : Seven.Data p m n) := paintFront (selectedF T D)

theorem selected_eq {n : ℕ} (D : Seven.Data p m n) :
    frontOnly T D = Screen.frontOnly T.book T.closed D (siteDigits p m n)
      (Seven.flatten p (colorBits*m) n) := rfl

include V in
theorem front_check (big : 400000000 ≤ digits p)
    (h : Readable B p m s D) (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (st : ∀ x, s x = scoreBits*u x) (large : ∀ x, 100 ≤ level p m (s x))
    (r : (x : X) → Scheme p m (s x)) (i : (x : X) → Fin (frontRows m (s x)))
    (hi : NatFast B (fun x => (i x).val)) (hr : CodesF B p m s r) :
    MenuCode.Checks B p 2 (fun x => frontDim m (s x))
      (five (testSpace p m s)) (testCost p m s) (fun x => checkFront T (D x) (r x) (i x)) := by
  intro Y E π e j hj
  have h₁ := accept T (s:=s ∘ π) (D:=fun y => D (π y)) (u:=u ∘ π)
    (r:=fun y => r (π y)) (i:=fun y => i (π y)) (j:=j) V big (h.pull e) (gain.pull e)
    (fun y => st (π y)) (fun y => large (π y)) (hr.pull e) (e.nat hi) hj
  exact h₁

include V in
theorem front_schedule (big : 400000000 ≤ digits p)
    (h : Readable B p m s D) (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (st : ∀ x, s x = scoreBits*u x) (large : ∀ x, 100 ≤ level p m (s x)) :
    MenuCode.Schedule B p 2 (fun x => frontDim m (s x)) (fun x => frontRows m (s x))
      (five (testSpace p m s)) (testCost p m s) (fun x => partialFront T (D x))
      (fun x i => checkFront T (D x) (partialFront T (D x) i.val) i) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro x i
    unfold partialFront
    rw [Front.scan,dite_eq_left i.isLt]
    rfl
  · intro Y E π e i hi r
    exact front_check T (s:=s ∘ π) (D:=fun y => D (π y)) (u:=u ∘ π) V
      big (h.pull e) (gain.pull e) (fun y => st (π y)) (fun y => large (π y))
      (fun y => partialFront T (D (π y)) (i y).val) i hi r

def frontSpace (p m : ℕ) (s : X → ℕ) := jobSpace (five (testSpace p m s)) (fun x => frontRows m (s x))

include V in
theorem select_front (big : 400000000 ≤ digits p)
    (h : Readable B p m s D) (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (st : ∀ x, s x = scoreBits*u x) (large : ∀ x, 100 ≤ level p m (s x)) :
    Paid B (frontSpace p m s) (testCost p m s) (M:=fun x => frontRows m (s x))
      (fun x => MenuCode.table (selectedF T (D x))) :=
  (front_schedule T (u:=u) V big h gain st large).run (front_width m h.length) (h.length.left (colorBits*m))

end BOne.Emitter
