import BOne.MainTurn

/- Adapted from Word3/MainSelector.lean in W1 for the B1 integer design. -/

/-! Bind the selector to one fixed instruction tree. Its word, clock
and input-size constants are chosen independently of the carry. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 940
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 185000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}

def view (j : Turn T w N K) := Relocate.view (Setup.ranks j.x)

structure Sent (j : Turn T w N K) (D : Device) (s : Store) : Prop where
  enter : Enter j D s
  input : (J j.x j.q).Given (view j s)

theorem Sent.stable (r : Sent j D s) (h : Keep s y 20 (Setup.front j.x)) :
    Sent j D y := by
  have u : (J j.x j.q).unchanged (view j s) (view j y) :=
    fun _ _ => h _ (.inr ((front j.x).trans (Nat.le_add_right ..)))
  exact ⟨r.enter.stable h,Job.Given.move (Setup.job_valid _ _) r.input u⟩

def sent (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) : Context (Turn T w N K) where
  n j := j.x.n
  first := 20
  fence j := Setup.front j.x
  ready := Sent
  stable := Sent.stable

theorem sentBack (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Embeds (sent T w N K) (Setup.source T w) (fun j => j.x) :=
  ⟨fun _ => rfl,(by decide : 18 ≤ 20),fun _ => rfl,fun h => h.enter.live.1⟩

structure Product (x : BOne.Setup.Data T w) (q : Mask x) (s : Store) : Prop where
  reg : ∃ W, (J x q).Regions (unit x) W
  fixed : Fixed x q s

end BOne.Main
