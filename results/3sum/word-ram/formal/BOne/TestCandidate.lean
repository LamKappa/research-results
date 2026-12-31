import BOne.FrontCharge

/-! A complete yes/no computation for one proposed row. The
running state contains the choices made at earlier coordinates. -/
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

include V in
theorem accept (big : 400000000 ≤ digits p)
    (h : Readable B p m s D) (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (st : ∀ x, s x = scoreBits*u x) (large : ∀ x, 100 ≤ level p m (s x))
    (rows : CodesF B p m s r) (idx : NatFast B (fun x => (i x).val))
    (ticket : NatFast B (fun x => serial (j x))) :
    Arrays.Scalar B (five (testSpace p m s)) (testCost p m s)
      (fun x => flag (checkFront T (D x) (r x) (i x) (j x))) := by
  let next := fun x => Function.update (r x) (i x) (j x)
  have now := from_front h.length rows
  have then' := from_front h.length (rows.update i idx (v:=j) ticket)
  have more := idx.add (NatFast.const B 1)
  have x₀ := supply_by_dot T V big idx h now gain st large
  have x₁ := supply_by_dot T V big more h then' gain st large
  have y₀ := kept_by_views T h now idx gain large
  have y₁ := kept_by_views T h then' more gain large
  have c := reversal T h.length gain large
  have first := base_charge T (D:=D) (r:=r) (i:=i) h.length idx x₀ c
  have size := space_fast p m h.length
  have pos := cost_pos p m s
  have s₂ := together_fast size size
  have m₁ : Num B (twice (testSpace p m s)) (testCost p m s)
      (fun x => okY T (D x) (r x) (i x) (j x)) :=
    Arrays.compare (f:=fun x => scoreY T (D x) (next x) ((i x).val+1))
      (g:=fun x => scoreY T (D x) (r x) (i x).val) y₁ y₀ size pos p
  have m₂ : Num B (triple (testSpace p m s)) (testCost p m s)
      (fun x => okX T (D x) (r x) (i x) (j x)) :=
    Arrays.compare (f:=fun x => scoreX T (D x) (next x) ((i x).val+1))
      (g:=fun x => baseCharge T (D x) (r x) (i x)) x₁ first s₂ pos (p^2)
  have u := Arrays.combine (h:=fun x => okY T (D x) (r x) (i x) (j x) *
    okX T (D x) (r x) (i x) (j x)) m₁ m₂ (together_fast size s₂) pos
    (fun ⦃_ _ _⦄ _ a b => a.mul b)
  exact u.replace fun x _ => check_eq T (D x) (r x) (i x) (j x)

end BOne.Emitter
