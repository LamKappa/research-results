import BOne.MainSelector
import BOne.RestoreReady

/- Adapted from Word3/MainCore.lean in W1 for the B1 integer design. -/

/-! The low controls, original-key banks, and the static part of the
selected projection suffice to recover the complete live input. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}

structure Core (j : Turn T w N K) (D : Device) (s : Store) : Prop where
  enter : Enter j D s
  result : Product j.x j.q (view j s)

def before (j : Turn T w N K) (s y : Store) : Prop :=
  ∀ i, i < 20 ∨ Setup.front j.x ≤ i → i < Setup.ranks j.x → y i = s i

theorem restore (r : Enter j D s) (done : Product j.x j.q (view j y))
    (prior : before j s y) : Core j D y := by
  have h : Setup.Ports j.x D s := r.live.1
  have e : ∀ i < 20, y i = s i :=
    fun i hi => prior i (.inl hi) (hi.trans_le (j.1.scratch.trans (front j.x)))
  have live := Setup.Selection.restore (q:=j.q) (y:=y) r.live.2 (fun i h => prior i (.inr h))
    done.fixed.state.fixed.inputs
  exact ⟨⟨⟨⟨h.tape,h.length,h.space,(e 17 (by decide)).trans h.arg⟩,live⟩,r.room,
    (e 18 (by decide)).trans r.carry,(e 19 (by decide)).trans r.one⟩,done⟩

def keepKey (j : Turn T w N K) (i : ℕ) : Prop :=
  i < Setup.ranks j.x ∨ (i < weight j.x ∧ needed (J j.x j.q) (i-Setup.ranks j.x))

theorem low {i : ℕ} (h : keepKey j i) : i < weight j.x := by
  rcases h with h|h
  · exact h.trans_le (above _ _)
  · exact h.1

theorem Core.move (r : Core j D s)
    (h : ∀ i, i < 20 ∨ Setup.front j.x ≤ i → keepKey j i → y i = s i) :
    Core j D y := by
  obtain ⟨W,reg⟩ := r.result.reg
  refine restore r.enter ⟨r.result.reg,r.result.fixed.move reg ?_⟩
    (fun i hi lt => h i hi (.inl lt))
  intro i fi
  have lt := (in_range reg fi).trans_le reg.boundary
  apply h (Setup.ranks j.x + i) (.inr ((front j.x).trans (Nat.le_add_right ..)))
  refine .inr ⟨?_,?_⟩
  · rw [←pos]
    exact Nat.add_lt_add_left lt _
  · rwa [Nat.add_sub_cancel_left]

theorem Core.stable (r : Core j D s) (h : Keep s y 20 (Setup.front j.x)) : Core j D y :=
  r.move (fun _ hi _ => h _ hi)

def core (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) : Context (Turn T w N K) where
  n j := j.x.n
  first := 20
  fence j := Setup.front j.x
  ready := Core
  stable := Core.stable

theorem coreBack (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Embeds (core T w N K) (Setup.live T w) (fun j => j.x) :=
  ⟨fun _ => rfl,(by decide : 18 ≤ 20),fun _ => rfl,fun h => h.enter.live⟩

def tailSafe (j : Turn T w N K) (s y : Store) : Prop :=
  ∀ i, ptr j.x 8 ≤ i → y i = s i

theorem tailSafe.trans (a : tailSafe j s y) (b : tailSafe j y z) : tailSafe j s z :=
  fun i hi => (b i hi).trans (a i hi)

def Picked : Goal (Turn T w N K) :=
  fun j D s y => Core j D y ∧ tailSafe j s y

end BOne.Main
