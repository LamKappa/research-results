import BOne.OldRepLists
import Word3.RankJob

/-! Adapted from Word3/SetupMatrix.lean. The only persistent records
are the seven dictionaries, the target representatives and the three
lists. This design does not require a W1 shift table. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
namespace BOne.Setup
open Word3 Word3.Ram Word3.Source Word3.Trie Word3.Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Rig κ p m k}

def common (x : Data T w) (u : Store) := occupied 7 x u ∧ repMap x u ∧ triple x u
def ticks (x : Data T w) := 7*x.n+(x.n+(x.n+x.n+x.n))

variable (T : Rig κ p m k) (w : ℕ)

theorem rep_stable : ArrayRun.Stable (bank 7 (T:=T) (w:=w)) listEnd
    (fun x y => repMap x y ∧ triple x y) := by
  rintro x m u ⟨h,g⟩ eq
  exact ⟨rep_live T w h (fun i l r => eq i l (r.trans_le (Nat.le_add_right ..))),
    triple_live T w g (fun i l r => eq i ((bank_le x).trans l) r)⟩

theorem core_ready : ArrayRun.Stable (front (T:=T) (w:=w)) listEnd common := by
  rintro x m u ⟨h,g⟩ eq
  have h₀ := bank_low x 7
  have h₁ : bank 7 x ≤ listEnd x := (bank_le x).trans (Nat.le_add_right ..)
  exact ⟨stable T w 7 h (fun _ l r => eq _ l (r.trans_le h₁)),
    rep_stable T w g (fun _ l r => eq _ (h₀.trans l) r)⟩

theorem assemble : ArrayRun.Run (source T w) ticks front listEnd common :=
  (store T w 7 le_rfl).bind (b:=fun _ => le_rfl) (s:=stable T w 7) (all_lists T w)
    (fun x => bank_low x 7) (fun x => (bank_le x).trans (Nat.le_add_right ..))

def live : Context (Data T w) :=
  ArrayRun.use (source T w) front listEnd common (fun _ => le_rfl) (core_ready T w)

theorem back : Embeds (live T w) (source T w) id :=
  ArrayRun.previous (C:=source T w) (fun _ => le_rfl) (core_ready T w)

theorem dictionaries : Embeds (live T w) (memory T w) id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => ⟨h.1,h.2.1⟩⟩

end BOne.Setup
