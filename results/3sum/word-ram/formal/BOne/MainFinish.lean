import BOne.MainTour

/- Adapted from Word3/MainFinish.lean in W1 for the B1 integer design. -/

/-! Consume the completed archive in the same machine run. The result
is stated on all original target positions in the final store. -/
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

def finalBoard (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) : Context (Input T w N K) where
  n u := u.x.n
  first := 18
  fence u := Setup.front u.x
  ready u := (BOne.Resolve.terminal (fun x => ptr x 9)).ready u.x
  stable := fun h e => (BOne.Resolve.terminal (fun x : BOne.Setup.Data T w => ptr x 9)).stable h e

theorem finalBack (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Embeds (finalBoard T w N K) (BOne.Resolve.terminal (fun x => ptr x 9)) Input.x :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h⟩

def expense (u : Input T w N K) := allCost u + cost u.x

attribute [local irreducible] per cost

theorem finish (P : Picker T w) (hn : P.N ≤ N)
    (A : Terminal T w (U κ p w)) :
    Does (board T w N A.K) expense (fun u _ _ y => u.x.inst.Answers y) := by
  have last := (BOne.Resolve.Turn.final T w).extend (finalBack T w N A.K)
  unfold expense
  refine (sweep P hn A).seq last (fun _ => rfl) (fun _ => rfl) ?_ (fun _ _ h => h)
  intro u D s y _ h
  exact BOne.Resolve.Turn.terminal_ready h.init.live.1 h.init.room h.bank

structure Program (T : BOne.Setup.Rig κ p m k) (w : ℕ) where
  N : ℕ
  K : ℕ
  code : Code
  stop : ℕ
  degree : ℕ
  clock : ℕ
  run : ∀ {u D s}, Init (board T w N K) u D s stop degree →
    ∃ y t, Run D.input D.length D.words D.limit code s y t ∧
      t ≤ charge u.x.n (expense u) clock ∧ u.x.inst.Answers y

theorem program (T : BOne.Setup.Rig κ p m k) (w : ℕ)
    (E : TrialSource T w) (A : Terminal T w (U κ p w)) : Nonempty (Program T w) := by
  obtain ⟨P⟩ := picker E
  obtain ⟨c,s,d,e,r⟩ := finish P le_rfl A
  exact ⟨P.N,A.K,c,s,d,e,r⟩

end BOne.Main
