import BOne.MainShield
import BOne.MaskRead

/- Adapted from Word3/MainValues.lean in W1 for the B1 integer design. -/

/-! The literal input addresses of one batch job. Both computations
look up unmasked grouped sums and then apply the stored deletion bit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 460000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}
variable {a : Index T w N K}

theorem base_read (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Embeds (stage T w N K) (Setup.live T w) data :=
  (readCore T w N K).chain (batch T w N K).inside

theorem input_read (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Embeds (stage T w N K) (Setup.source T w) data :=
  (Setup.back T w).chain (base_read T w N K)

theorem mask_read (r : (stage T w N K).ready a D s) :
    Fixed (data a) (carry a) (Relocate.view (Setup.ranks (data a)) s) ∧
    ∃ W, (J (data a) (carry a)).Regions (unit (data a)) W ∧
      Setup.ranks (data a)+unit (data a) ≤ D.words := by
  have u := (stage_active r).good
  obtain ⟨W,h⟩ := u.result.reg
  exact ⟨u.result.fixed,W,h,(pos _).le.trans
    ((before_end (data a) 1 (by decide)).trans u.enter.room)⟩

def task (a : Index T w N K) : terms (data a) :=
  Bins.Batch.job (C:=active T w N K) (κ:=κ) (p:=p) a

theorem scheduled (a : Index T w N K) :
    task a ∈ Columns.schedule (BOne.Dims.internal κ (data a).n+1) (Bins.capacity p) :=
  List.get_mem _ a.1.2

def f (a : Index T w N K) := left (data a) (carry a) (task a)
def g (a : Index T w N K) := right (data a) (carry a) (task a)
def lsize (a : Index T w N K) := (data a).inst.a
def rsize (a : Index T w N K) := (data a).inst.b

def ldata (a : Index T w N K) (i : Fin (lsize a)) := f a ((data a).inst.A i)
def rdata (a : Index T w N K) (i : Fin (rsize a)) := g a ((data a).inst.B i)

theorem left_local (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Fill.Local (stage T w N K) lsize ldata := by
  have e := (Setup.dictionaries T w).chain (readCore T w N K)
  intro Y E π h i hi
  exact maskA (u:=data) carry task (base_read T w N K) mask_read
    ((batch T w N K).localA ((Setup.countA T w).pullBOne e) ((Setup.weightA T w).pullBOne e)) h i hi

theorem right_local (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Fill.Local (stage T w N K) rsize rdata := by
  have e := (Setup.dictionaries T w).chain (readCore T w N K)
  intro Y E π h i hi
  exact maskB (u:=data) carry task (base_read T w N K) mask_read
    ((batch T w N K).localB ((Setup.countB T w).pullBOne e) ((Setup.weightB T w).pullBOne e)) h i hi

end BOne.Main
