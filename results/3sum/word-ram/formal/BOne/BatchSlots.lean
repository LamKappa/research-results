import BOne.QuerySpace

/-! Fixedly many independent grid calls can share one temporary region.
An individual call may change its own vector, the scratch prefix and
the common temporary band. Earlier output columns survive. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 8600
set_option synthInstance.maxSize 12000
namespace BOne.Window
open Word3 Word3.Ram
variable {X : Type} {E C : Context X} {L : X → ℕ} {R S P : Goal X}

theorem repeat_two (a : Does C L R) (b : Does E L S)
    (sn : ∀ x, E.n x = C.n x) (sf : ∀ x, E.fence x = C.fence x)
    (pass : ∀ {x D m y}, C.ready x D m → R x D m y → E.ready x D y)
    (combine : ∀ {x D m y z}, C.ready x D m → R x D m y → S x D y z → P x D m z) :
    Does C L P := by
  obtain ⟨c,s,d,e,q⟩ := a.seq b sn sf pass combine
  refine ⟨c,s,d,e+e+1,?_⟩
  intro x D m h
  obtain ⟨y,t,r,g,u⟩ := q h
  refine ⟨y,t,r,?_,u⟩
  apply g.trans
  apply le_trans _ (charge.plus (le_refl (charge (C.n x) (L x) e))
    (le_refl (charge (C.n x) (L x) e)))
  rw [charge,charge,←Nat.add_mul]
  apply Nat.mul_le_mul_right
  dsimp only
  omega

namespace Board
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}
local notation "V" => Board T w U cut
local notation "G" => Grid T w U cut

def Shield (b : V) (i : Triple p) (m y : Store) :=
  ∀ u, b.K ≤ u → u < b.low → (u < port i b ∨ port i b + b.queries ≤ u) → y u = m u

structure Saved (i : Triple p) (b : V) (D : Device) (m y : Store) : Prop where
  stable : (G).ready b D y
  table : b.stored i y
  frame : b.Shield i m y

def Built (l : Finset (Triple p)) (b : V) (D : Device) (_ y : Store) :=
  (G).ready b D y ∧ ∀ i ∈ l, b.stored i y

theorem preserve {b : Board T w U cut} {D : Device} {m y : Store} {i j : Triple p}
    (h : Saved i b D m y) (r : b.stored j m) (hne : j ≠ i) :
    b.stored j y := by
  intro u
  have lt : u.val < b.queries := u.isLt
  have above := (b.segment Side.lhs).1.trans
    ((Nat.le_add_right ..).trans (b.after_bank j Side.lhs))
  have hi := b.port_le j
  have sep := b.apart hne
  exact (h.frame _ (by omega) (by omega) (by omega)).trans (r u)

theorem collect (all : ∀ i, Does G bill (Saved i)) (l : Finset (Triple p)) :
    Does G bill (Built l) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    refine ⟨.skip,0,0,0,?_⟩
    intro b D m h
    exact ⟨m,1,.skip,by simp [charge],h.data,by simp⟩
  | @insert i l hi ih =>
    apply repeat_two ih (all i) (fun _ => rfl) (fun _ => rfl) (fun _ h => h.1)
    intro b D m y z _ init h
    refine ⟨h.stable,?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hm
    · exact h.table
    exact preserve h (init.2 u hm) (fun e => hi (e ▸ hm))

def packed (T : Setup.Rig κ p m k) (w U cut : ℕ) : Context (Board T w U cut) where
  n b := b.r.n
  first := 1
  fence := K
  ready b D y := Built Finset.univ b D y y
  stable := by
    rintro b D m y ⟨h,t⟩ f
    refine ⟨(Grid T w U cut).stable h f,?_⟩
    intro i hi v
    have le := (b.segment Side.lhs).1.trans
      ((Nat.le_add_right ..).trans (b.after_bank i Side.lhs))
    exact (f _ (.inr (by omega))).trans (t i hi v)

theorem prior : Embeds (packed T w U cut) G id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.1⟩

end Board
end BOne.Window
