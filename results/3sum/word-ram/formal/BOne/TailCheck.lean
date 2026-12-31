import BOne.TrialTail

/-! Evaluate the actual numerator-free tail counts before and after
a proposed row. Every rejected candidate is charged. -/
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


theorem count_tail (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (h : Readable B p m s D) (k : FrontMap B p m s (fun x => Emitter.frontOnly T (D x)))
    (large : ∀ x, 100 ≤ level p m (s x))
    (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (a : CodesT B p m s r) (w : NatFast B t) :
    Arrays.Num B (Join.work p m s) (testCost p m s)
      (fun x => scoreTail T (D x) (r x) (t x)) := by
  have q := Join.count_run T big hm hn large (project_read h w)
    (project_mark h.length k a w) (fun x => (stable_probes T (D x) (r x) (t x)).le.trans
      (probe_bound T big hm (hn x) (D x))) gain
  exact q.replace fun x _ => congrArg (fun n : ℕ => (n:ℤ))
    (tail_count T (D x) (r x) (t x))

def checkTail {n : ℕ} (D : Seven.Data p m n) (r : TailScheme p m n)
    (i : Fin (tailRows m n)) :=
  let sc := Tail.score (providers T.book (T.Active n) D (Emitter.frontOnly T D))
    (Screen.diff T.book (pointDigits p m n)) (demand T.book D (Seven.flatten p (tailBits*m) n))
    (Rank.menu p (pointLength m n) 1) r i
  Rank.Test.check sc sc sc

theorem guard_eq {n : ℕ} (D : Seven.Data p m n) (r : TailScheme p m n)
    (i : Fin (tailRows m n)) (j : Rank.Index p (pointLength m n) 1) :
    (boolNat (scoreTail T D (Function.update r i j) (i.val+1)*p ≤
      8*1*scoreTail T D r i.val):ℤ) = flag (checkTail T D r i j) := by
  let sc := Tail.score (providers T.book (T.Active n) D (Emitter.frontOnly T D))
    (Screen.diff T.book (pointDigits p m n)) (demand T.book D (Seven.flatten p (tailBits*m) n))
    (Rank.menu p (pointLength m n) 1) r i
  change (boolNat (sc.Pass j):ℤ) = flag (Rank.Test.check sc sc sc j)
  by_cases a : sc.Pass j <;> simp [boolNat,flag,Rank.Test.check,a]

theorem work_fast (p m : ℕ) (w : Width B s) : NatFast B (Join.work p m s) :=
  (NatFast.const B 1).add ((level_fast p m w).pow (memBits+2))

theorem tail_gate (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (h : Readable B p m s D) (k : FrontMap B p m s (fun x => Emitter.frontOnly T (D x)))
    (large : ∀ x, 100 ≤ level p m (s x))
    (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (a : CodesT B p m s r) (idx : NatFast B (fun x => (i x).val))
    (ticket : NatFast B (fun x => serial (j x))) :
    Arrays.Scalar B (twice (Join.work p m s)) (testCost p m s)
      (fun x => flag (checkTail T (D x) (r x) (i x) (j x))) := by
  have old := count_tail T big hm hn h k large gain a idx
  have proposed := count_tail T big hm hn h k large gain (a.update i idx (v:=j) ticket)
    (idx.add (.const _ 1))
  have checked := Arrays.compare
    (f:=fun x => scoreTail T (D x) (Function.update (r x) (i x) (j x)) ((i x).val+1))
    (g:=fun x => scoreTail T (D x) (r x) (i x).val)
    proposed old (work_fast p m h.length) (cost_pos p m s) p
  exact checked.replace fun x _ => guard_eq T (D x) (r x) (i x) (j x)

end BOne.Emitter
