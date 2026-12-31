import BOne.FindDriver
import BOne.FindSuffix

/- Adapted from Word3/ResolveStage.lean in W1 for the B1 integer design. -/

/-! An interface indexed by an arbitrary outer tour. The three pointer
functions are computed from the setup tape and its base register. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X : Type} {U : X → BOne.Setup.Data T w}
  {I : (x : X) → Fin (carries κ (U x).n)} {O W R : BOne.Setup.Data T w → ℕ}

structure Addresses (O W R : BOne.Setup.Data T w → ℕ) : Prop where
  output : NatFast (Setup.source T w) O
  work : NatFast (Setup.source T w) W
  bank : NatFast (Setup.source T w) R
  low : ∀ u, Setup.front u ≤ W u
  gap : ∀ u, stop (W u) u.n ≤ R u

def actual (U : X → BOne.Setup.Data T w) (I : (x : X) → Fin (carries κ (U x).n))
    (O : BOne.Setup.Data T w → ℕ) := fun x => located (U x) (I x) (O (U x))

def stage (U : X → BOne.Setup.Data T w) (I : (x : X) → Fin (carries κ (U x).n))
    (O W R : BOne.Setup.Data T w → ℕ) :=
  mounted (actual U I O) (fun x => W (U x)) (fun x => R (U x))

theorem supply {x : X} {D : Device} {r : Store}
    (ports : Setup.Ports (U x) D r) (common : Setup.common (U x) r)
    (ord : r 18 = ((I x).val:ℤ)) (avail : (actual U I O x).available r)
    (left : Setup.tail (U x) ≤ W (U x)) (high : Setup.front (U x) ≤ O (U x))
    (right : O (U x)+2*Bins.size (U x).inst p m k (U x).n ≤ W (U x))
    (space : need (U x) (R (U x)) ≤ D.words) :
    (stage U I O W R).ready x D r :=
  ⟨ports,common,ord.trans (congrArg Nat.cast (located_word (U x) (I x) (O (U x)))).symm,
    avail,left,high,right,space⟩

structure DoneAt (u : BOne.Setup.Data T w) (i : Fin (carries κ u.n)) (R : ℕ)
    (D : Device) (r y : Store) : Prop where
  ports : Setup.Ports u D y
  common : Setup.common u y
  control : y 17 = r 17 ∧ y 18 = r 18 ∧ y 19 = r 19
  kept : ∀ j, Setup.front u ≤ j → j < Setup.tail u → y j = r j
  step : Suffix u R (i.val+1) r → Suffix u R i.val y

namespace Addresses
variable (a : Addresses O W R)
include a

theorem driver (U : X → BOne.Setup.Data T w) (I : (x : X) → Fin (carries κ (U x).n)) :
    Driver (actual U I O) (fun x => W (U x)) (fun x => R (U x)) := by
  have e := mounted_source (V:=actual U I O) (W:=fun x => W (U x)) (R:=fun x => R (U x))
  exact ⟨e.nat a.output,e.nat a.work,e.nat a.bank,fun x => a.low (U x),fun x => a.gap (U x)⟩

theorem run (U : X → BOne.Setup.Data T w) (I : (x : X) → Fin (carries κ (U x).n)) :
    Does (stage U I O W R) (fun x => allowance (U x))
      (fun x => DoneAt (U x) (I x) (R (U x))) := by
  have d := a.driver U I
  apply d.body.imp
  intro x D r y _ h
  exact ⟨h.1.ports,h.1.common,d.controls h,d.banks h,
    fun old => old.next (i:=I x) (out:=O (U x)) h.2.2⟩

end Addresses
end BOne.Resolve
