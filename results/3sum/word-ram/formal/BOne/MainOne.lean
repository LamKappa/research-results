import BOne.MainProject
import BOne.MainProduce
import BOne.FindTurn

/- Adapted from Word3/MainOne.lean in W1 for the B1 integer design. -/

/-! Selection, all monomial writes, recovery and the exact probes are
charged to the same invocation. Its new archive slot extends every
already verified suffix of larger carry ordinals. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1300
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}

def found (j : Turn T w N K) := price j + (inst j).c

def Prepared : Goal (Turn T w N K) :=
  fun j D s y => Active j D y ∧ tailSafe j s y

theorem prepare (P : Picker T w) (hn : P.N ≤ N) (K : ℕ) :
    Does (start T w N K) found Prepared := by
  refine (select P hn K).seq (copy T w N K) (fun _ => rfl) (fun _ => rfl)
    (fun _ r => r.1) ?_
  exact fun _ h r => ⟨r.1,tailSafe.trans h.2 r.2⟩

def spent (j : Turn T w N K) := found j + decoding j

theorem monomials (P : Picker T w) (hn : P.N ≤ N) (A : Terminal T w (U κ p w)) :
    Does (start T w N A.K) spent Decoded := by
  refine (prepare P hn A.K).seq (computed A N) (fun _ => rfl) (fun _ => rfl)
    (fun _ r => r.1) ?_
  exact fun _ h r => ⟨r.good,r.output,tailSafe.trans h.2 r.saved⟩

def stepCost (j : Turn T w N K) := spent j + cost j.x

def suffix (x : BOne.Setup.Data T w) (i : ℕ) (s : Store) := BOne.Resolve.Suffix x (ptr x 9) i s

theorem tailSafe.suffix_move {i : ℕ} (keep : tailSafe j s y) (h : suffix j.x i s) :
    suffix j.x i y :=
  BOne.Resolve.Suffix.move h (fun _ lo _ => keep _ ((monotone j.x (by decide : 8≤9)).trans lo))

structure Finished (j : Turn T w N K) (D : Device) (s y : Store) : Prop where
  enter : Enter j D y
  advance : suffix j.x (Columns.carryWord j.q + 1) s → suffix j.x (Columns.carryWord j.q) y

theorem one (P : Picker T w) (hn : P.N ≤ N) (A : Terminal T w (U κ p w)) :
    Does (start T w N A.K) stepCost Finished := by
  refine (monomials P hn A).seq (BOne.Resolve.Turn.run T w N A.K) (fun _ => rfl) (fun _ => rfl)
    (fun _ r => ⟨r.good.enter,r.good.result.fixed,r.output⟩) ?_
  exact fun _ r g => ⟨g.enter,fun h => g.step (r.saved.suffix_move h)⟩

def per (x : BOne.Setup.Data T w) := 8*cost x

theorem step_bound (j : Turn T w N K) : stepCost j ≤ per j.x := by
  have a : (inst j).a ≤ cost j.x := j.x.ok.lengthA.trans (big_time j.x)
  have b : (inst j).b ≤ cost j.x := j.x.ok.lengthB.trans (big_time j.x)
  have c : (inst j).c ≤ cost j.x := j.x.ok.lengthC.trans (big_time j.x)
  have d := (narrow j.x).trans (time j.x)
  unfold stepCost spent found price decoding budget per
  omega

theorem single (P : Picker T w) (hn : P.N ≤ N) (A : Terminal T w (U κ p w)) :
    Does (start T w N A.K) (fun j => per j.x) Finished :=
  (one P hn A).widen step_bound

end BOne.Main
