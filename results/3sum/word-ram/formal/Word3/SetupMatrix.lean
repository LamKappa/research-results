import Word3.RepLists
import Word3.RankJob

/-! Assemble all seven dictionaries, all compact lists, the target
representative map and the shift matrix before the carry loop. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Setup
open Ram Source Trie Probe.Axes Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

def shifts (x : Prepare.Data T w) (u : Store) :=
  Schedule.Stored u (coeff x) (candidate T.block x.copies)

def common (x : Prepare.Data T w) (u : Store) :=
  occupied 7 x u ∧ (repMap x u ∧ triple x u) ∧ shifts x u

def ticks (x : Prepare.Data T w) := 7*x.n + ((x.n+(x.n+x.n+x.n)) + Prepare.per p m k x.n)

variable (T : Routes.Kit κ p m k) (w : ℕ)

theorem shift_stable : ArrayRun.Stable (listEnd (T:=T) (w:=w)) tail shifts := by
  intro x m y h g i j
  have i' := Nat.mul_le_mul_right x.bits i.isLt
  rw [Nat.succ_mul] at i'
  have j' : j.val < x.bits := j.isLt
  have h₁ := limit_place x
  have h₂ : tail x = coeff x+x.copies*x.bits := rfl
  apply (g _ _ _).trans (h i j)
  · omega
  · change coeff x+i.val*x.bits+j.val < tail x
    omega

theorem write_shift :
    ArrayRun.Run (memory T w) (fun x => Prepare.per p m k x.n) listEnd tail shifts := by
  have e := opened T w
  have r := raw T w
  have hm := ((Width.outer T.cfg r.size).left k).pull e
  have hn := hm.bitsPer (p:=p) (m:=m)
  have hb : NatFast (memory T w) coeff :=
    e.nat ((ranks_read T w).add (r.offset rankOrder))
  have free : Fill.Free (memory T w) coeff Prepare.Data.cells := by
    constructor
    · intro x D m h
      exact ⟨(bank_low x 7).trans ((bank_le x).trans (ranks_le x)),h.1.space⟩
    · intro x D m u h k
      have H := (bank_le x).trans (ranks_le x)
      exact home h fun j hj => k j (.inl (hj.trans_le H))
  apply (Schedule.write_matrix T.block.design hm hn hb free).imp
  rintro x D y u _ ⟨h,k,g⟩
  refine ⟨h,?_,g⟩
  intro i _ t hi
  exact k i t (hi.imp_left fun l => l.trans_le (limit_place x))

theorem rep_stable : ArrayRun.Stable (bank 7 (T:=T) (w:=w)) listEnd
    (fun x y => repMap x y ∧ triple x y) := by
  rintro x m u ⟨h,g⟩ eq
  exact ⟨rep_live T w h (fun i l r => eq i l (r.trans_le (Nat.le_add_right ..))),
    triple_live T w g (fun i l r => eq i ((bank_le x).trans l) r)⟩

theorem core_ready : ArrayRun.Stable (front (T:=T) (w:=w)) tail common := by
  rintro x m u ⟨h,g,r⟩ eq
  have h₀ := bank_low x 7
  have h₁ : bank 7 x ≤ listEnd x := (bank_le x).trans (Nat.le_add_right ..)
  have h₂ := (limit_place x).trans (coeff_le x)
  exact ⟨stable T w 7 h (fun _ l r => eq _ l (r.trans_le (h₁.trans h₂))),
    rep_stable T w g (fun _ l r => eq _ (h₀.trans l) (r.trans_le h₂)),
    shift_stable T w r (fun _ l r => eq _ ((h₀.trans h₁).trans l) r)⟩

theorem assemble : ArrayRun.Run (source T w) ticks front tail common := by
  have a := (all_lists T w).follow (write_shift T w)
    (fun x => ⟨(Nat.le_succ 17).trans (front_le x),bank_low x 7⟩)
    (fun x => (bank_le x).trans (Nat.le_add_right ..))
    (fun x => (limit_place x).trans (coeff_le x))
    (rep_stable T w)
  exact (store T w 7 le_rfl).bind (b:=fun _ => le_rfl) (s:=stable T w 7) a
    (fun x => bank_low x 7) (fun x => (bank_le x).trans ((ranks_le x).trans (coeff_le x)))

def live : Context (Prepare.Data T w) :=
  ArrayRun.use (source T w) front tail common (fun _ => le_rfl) (core_ready T w)

theorem back : Embeds (live T w) (source T w) id :=
  ArrayRun.previous (C:=source T w) (fun _ => le_rfl) (core_ready T w)

theorem dictionaries : Embeds (live T w) (memory T w) id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => ⟨h.1,h.2.1⟩⟩

end Word3.Setup
