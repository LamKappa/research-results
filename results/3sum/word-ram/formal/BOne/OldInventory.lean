import BOne.OldCatalog

/- Adapted from Word3/Inventory.lean in the W1 proof. Fixed B1 layout and dimensions. -/

/-! Consecutive disjoint bank construction. No pre-sorted records or
value-domain array is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace BOne.Setup
open Word3
open Ram Source Trie Trie.Model Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Rig κ p m k}

def occupied (i : ℕ) (x : Data T w) (y : Store) :=
  ∀ b : Fin 7, b.val < i → Has b.val (catalog T w b).size (catalog T w b).fields x y

theorem stable (T : Rig κ p m k) (w i : ℕ) :
    ArrayRun.Stable (front (T:=T) (w:=w)) (bank i) (occupied i) := by
  intro x a b h e j hj
  exact persistent j.val (catalog T w j).fields (catalog T w j).short (h j hj)
    (fun l low high => e l ((bank_low x _).trans low) (high.trans_le (monotone x hj)))

theorem store (T : Rig κ p m k) (w i : ℕ) (hi : i ≤ 7) :
    ArrayRun.Run (source T w) (fun x => i*x.n) front (bank i) (occupied i) := by
  induction i with
  | zero =>
    refine ⟨.skip,0,0,0,?_⟩
    intro x D m r
    exact ⟨m,_,.skip,by simp [charge],r.data,fun _ _ _ _ => rfl,fun j h => by omega⟩
  | succ i ih =>
    have u := ih (by omega)
    let r : Fin 7 := ⟨i,hi⟩
    have step := ArrayRun.Run.follow u (build_slot T w r)
      (fun x => ⟨(Nat.le_succ _).trans (front_le x),le_rfl⟩)
      (fun x => bank_low x i) (fun x => monotone x (Nat.le_succ _)) (stable T w i)
    have res : ArrayRun.Run (source T w) (fun x => i*x.n+x.n) front (bank (i+1))
        (occupied (i+1)) := by
      apply step.imp
      intro x y t j hj
      by_cases h : j.val < i
      · exact t.1 j h
      · have e : j=r := Fin.ext (by unfold r;dsimp;omega)
        subst j;exact t.2
    exact res.enlarge (fun _ => le_rfl) (fun _ => le_rfl) (fun x => (Nat.succ_mul i x.n).symm.le)

def memory (T : Rig κ p m k) (w : ℕ) : Context (Data T w) :=
  ArrayRun.use (source T w) front (bank 7) (occupied 7) (fun _ => le_rfl) (stable T w 7)

theorem opened (T : Rig κ p m k) (w : ℕ) : Embeds (memory T w) (source T w) id :=
  ArrayRun.previous (C:=source T w) (fun _ => le_rfl) (stable T w 7)

theorem active (T : Rig κ p m k) (w : ℕ) (b : Fin 7) :
    Seats (memory T w) κ (catalog T w b).size (table b.val) (catalog T w b).fields := by
  intro x D m e
  have l : front x ≤ table b.val x := (bank_low x _).trans (Nat.le_add_right ..)
  exact ⟨l,(span_le x _ ((catalog T w b).short x)).trans (in_room _ b.isLt e.1),
    e.2 b b.isLt⟩

end BOne.Setup
