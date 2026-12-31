import BOne.OldRepSlots

/- Adapted from Word3/RepLists.lean in the W1 proof. Fixed B1 layout and dimensions. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace BOne.Setup
open Word3
open Ram Source Trie Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Rig κ p m k}
variable {x : Data T w} {D : Device} {y z : Store}
  {N M : Data T w → ℕ} {v : (x : Data T w) → Fin (N x) → ℤ}
  {i j : ℕ}

def triple (x : Data T w) (u : Store) :=
  ColReady 0 A x u ∧ ColReady 1 B x u ∧ ColReady 2 C x u

variable (T : Rig κ p m k) (w : ℕ)

theorem triple_live : ArrayRun.Stable ranks listEnd (triple (T:=T) (w:=w)) := by
  rintro x y z ⟨a,b,c⟩ e
  exact ⟨list_alive x.ok.lengthA (by decide) a e,list_alive x.ok.lengthB (by decide) b e,
    list_alive x.ok.lengthC (by decide) c e⟩

theorem frame_seq {a b : Data T w → ℕ} {x : Data T w} {y u z : Store}
    (f : ArrayRun.Frame (memory T w) a b x y u) (g : ArrayRun.Frame (memory T w) a b x u z) :
    ArrayRun.Frame (memory T w) a b x y z := fun i h e o => (g i h e o).trans (f i h e o)

theorem lists :
    ArrayRun.Run (memory T w) (fun x => x.n+x.n+x.n) ranks listEnd triple := by
  have a := listing (firstA T w) (shape (i:=0) (by decide)
    (firstA T w).col.count (fun x => x.ok.lengthA))
  have b := listing (firstB T w) (shape (i:=1) (by decide)
    (firstB T w).col.count (fun x => x.ok.lengthB))
  have c := listing (firstC T w) (shape (i:=2) (by decide)
    (firstC T w).col.count (fun x => x.ok.lengthC))
  have g : ArrayRun.Run (memory T w) (fun x => x.inst.a+x.inst.b) ranks listEnd
      (fun x u => ColReady 0 A x u ∧ ColReady 1 B x u) := by
    apply Does.seq a b (fun _ => rfl) (fun _ => rfl) (fun _ h => h.1)
    rintro x _ _ _ _ _ ⟨_,ha,ea⟩ ⟨r,hb,eb⟩
    exact ⟨r,frame_seq T w (list_frame x.ok.lengthA (by decide) ha)
      (list_frame x.ok.lengthB (by decide) hb),
      list_earlier (v:=A) x.ok.lengthA (by decide : 0 < 1) (by decide) ea hb,eb⟩
  have all : ArrayRun.Run (memory T w) (fun x => x.inst.a+x.inst.b+x.inst.c)
      ranks listEnd triple := by
    apply Does.seq g c (fun _ => rfl) (fun _ => rfl) (fun _ h => h.1)
    rintro x _ _ _ _ _ ⟨_,h,ea,eb⟩ ⟨r,hc,ec⟩
    exact ⟨r,frame_seq T w h (list_frame x.ok.lengthC (by decide) hc),
      list_earlier x.ok.lengthA (by decide : 0 < 2) (by decide) ea hc,
      list_earlier x.ok.lengthB (by decide : 1 < 2) (by decide) eb hc,ec⟩
  exact Does.widen all (fun x =>
    Nat.add_le_add (Nat.add_le_add x.ok.lengthA x.ok.lengthB) x.ok.lengthC)

theorem rep_live : ArrayRun.Stable (bank 7) ranks (repMap (T:=T) (w:=w)) := by
  intro x m u h keep i
  have hi := i.isLt.trans_le x.ok.lengthC
  exact (keep _ (Nat.le_add_right ..) (Nat.add_lt_add_left hi _)).trans (h i)

theorem all_lists :
    ArrayRun.Run (memory T w) (fun x => x.n+(x.n+x.n+x.n)) (bank 7) listEnd
      (fun x u => repMap x u ∧ triple x u) :=
  ArrayRun.Run.follow (dense_map T w) (lists T w)
    (fun x => ⟨(Nat.le_succ 17).trans (front_le x),bank_low x 7⟩)
    bank_le (fun _ => Nat.le_add_right ..) (rep_live T w)

end BOne.Setup
