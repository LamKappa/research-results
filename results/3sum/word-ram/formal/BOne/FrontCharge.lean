import BOne.FirstTest
import BOne.PaintMaps
import BOne.WordCombine
import BOne.SelectLoop

/-! Both inequalities at a front candidate are checked from their
paid integer scores. The bound for the coincident site is computed
with the cardinality of the actual reverse population. -/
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

theorem level_fast (p m : ℕ) (w : Width B s) :
    NatFast B (fun x => level p m (s x)) :=
  (w.left (Seven.length p m)).capacity 2

theorem cost_pos (p m : ℕ) (s : X → ℕ) (x : X) : 0 < testCost p m s x :=
  Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))

theorem space_fast (p m : ℕ) (w : Width B s) : NatFast B (testSpace p m s) :=
  (level_fast p m w).pow (memBits+1)

def checkFront {n : ℕ} (D : Seven.Data p m n) (r : Scheme p m n)
    (i : Fin (frontRows m n)) :=
  let z := contest T D
  let h := evaluator p m n
  Rank.Test.check (z.first h r i) (z.second h r i) (z.first h r i)

def baseCharge {n : ℕ} (D : Seven.Data p m n) (r : Scheme p m n)
    (i : Fin (frontRows m n)) :=
  scoreX T D r i.val + p*(basis T n * p^(frontRows m n-i.val))

def okY {n : ℕ} (D : Seven.Data p m n) (r : Scheme p m n)
    (i : Fin (frontRows m n)) (j : choices p m n) :=
  boolNat (scoreY T D (Function.update r i j) (i.val+1)*p ≤ 8*1*scoreY T D r i.val)
def okX {n : ℕ} (D : Seven.Data p m n) (r : Scheme p m n)
    (i : Fin (frontRows m n)) (j : choices p m n) :=
  boolNat (scoreX T D (Function.update r i j) (i.val+1)*p^2 ≤ 8*1*baseCharge T D r i)

theorem check_eq {n : ℕ} (D : Seven.Data p m n) (r : Scheme p m n)
    (i : Fin (frontRows m n)) (j : choices p m n) :
    ((okY T D r i j * okX T D r i j:ℕ):ℤ) = flag (checkFront T D r i j) := by
  let y := (contest T D).first (evaluator p m n) r i
  let x := (contest T D).second (evaluator p m n) r i
  change ((boolNat (y.Pass j)*boolNat (x.Pass j):ℕ):ℤ) = flag (Rank.Test.check y x y j)
  by_cases a : y.Pass j <;> by_cases b : x.Pass j <;> simp [boolNat,flag,Rank.Test.check,a,b]

def twice (S : X → ℕ) := together S S
def triple (S : X → ℕ) := together S (twice S)
def five (S : X → ℕ) := together (twice S) (triple S)

theorem base_charge (w : Width B s) (idx : NatFast B (fun x => (i x).val))
    (a : Num B (testSpace p m s) (testCost p m s) (fun x => scoreX T (D x) (r x) (i x).val))
    (z : Num B (testSpace p m s) (testCost p m s) (fun x => basis T (s x))) :
    Num B (twice (testSpace p m s)) (testCost p m s)
      (fun x => baseCharge T (D x) (r x) (i x)) := by
  have q := ((w.left (colorBits*m)).sub idx).capacity p
  refine combine a z (space_fast _ _ w) (cost_pos p m s) ?_
  intro Y E π e g h
  exact g.add ((NatFast.const E p).mul (h.mul (e.nat q)))

end BOne.Emitter
