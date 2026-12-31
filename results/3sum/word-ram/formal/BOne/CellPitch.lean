import BOne.RowAccess

/-! Address arithmetic of the caller's padded target rectangle. Only
the initial p^a columns are required in a row. Fill the remainder with
additional valid calls by reducing the high ordinal modulo p^a. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
namespace BOne.Window
open Word3 Word3.Ram Word3.Rank.Packed
variable {κ p m k w U cut : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}

namespace Page
variable (r : Page T w U)

def targetPos (i : Fin r.inst.c) := Fin.natAdd (r.inst.a+r.inst.b) i
def targetKey (i : Fin r.inst.c) := Side.dst.coordinate r (r.inst.C i)
def targetInk (i : Fin r.inst.c) := Side.dst.paintOf r (r.inst.C i)

theorem target_code {y : Store} (h : r.Stored y) (i : Fin r.inst.c) :
    let a := (r.targetPos i).val
    y (r.j.O+a) = (pack (r.targetKey i).1:ℤ) ∧
    y (r.j.O+r.j.total+a) = (pack (r.targetKey i).2:ℤ) ∧
    y (r.j.O+2*r.j.total+a) = (r.targetInk i:ℤ) := by
  have e : r.j.all (r.targetPos i) = r.D.z (r.inst.C i) :=
    (Resolve.View.inputs (p:=p) r.inst r.j.b (r.n^κ) r.j.q).2.2 i
  intro a
  exact ⟨(h.labels.high _).trans (congrArg (fun v => (pack (r.P.high v):ℤ)) e),
    (h.labels.middle _).trans (congrArg (fun v =>
      (pack (Rank.middleMap r.b r.c r.P v):ℤ)) e),
    (h.labels.tail _).trans (congrArg (fun v =>
      (pack (Rank.tailMap r.b r.c r.P v):ℤ)) e)⟩

def goal (i : Fin r.rows) : Fin r.inst.c := (finProdFinEquiv.symm i).1
def lower (i : Fin r.rows) : Fin (p^r.a) :=
  ⟨(finProdFinEquiv.symm i).2.val % (p^r.a),Nat.mod_lt _ (Nat.pow_pos hp.out.pos)⟩
def inner (i : Fin r.rows) := (Numbering.labels p r.a).symm (r.lower i)
def offset (i : Fin r.inst.c) (u : Rank.Dig p r.a) : Fin r.rows :=
  finProdFinEquiv (m:=r.inst.c) (n:=p^r.j.h) (i,Fin.castLE (Nat.pow_le_pow_right hp.out.pos r.high)
    (Numbering.labels p r.a u))

theorem offset_nat (i : Fin r.inst.c) (u : Rank.Dig p r.a) :
    (r.offset i u).val = i.val*p^r.j.h + (Numbering.labels p r.a u).val := by
  change (Numbering.labels p r.a u).val+p^r.j.h*i.val = _
  rw [add_comm,mul_comm]

theorem correct (i : Fin r.inst.c) (u : Rank.Dig p r.a) :
    r.goal (r.offset i u) = i ∧ r.inner (r.offset i u) = u := by
  simp only [goal,offset,inner,lower,Equiv.symm_apply_apply,Fin.val_castLE]
  have e : (⟨(Numbering.labels p r.a u).val % (p^r.a),
      Nat.mod_lt _ (Nat.pow_pos hp.out.pos)⟩ : Fin (p^r.a)) = Numbering.labels p r.a u :=
    Fin.ext (Nat.mod_eq_of_lt (Numbering.labels p r.a u).isLt)
  rw [e,Equiv.symm_apply_apply]
  simp
end Page

namespace Board
variable {X : Type} {E : Context X} {π : X → Board T w U cut}
  (e : Embeds E (ctx T w U cut) π)
  {i : (x : X) → Fin (π x).r.rows} (hi : NatFast E (fun x => (i x).val))
include e hi
theorem indices :
    NatFast E (fun x => ((π x).r.goal (i x)).val) ∧
      Series E (N:=fun x => (π x).r.a) (fun x => (π x).r.inner (i x)) := by
  have h := (height (T:=T) (w:=w) (U:=U) (cut:=cut)).pull e
  have l := (sizes (T:=T) (w:=w) (U:=U) (cut:=cut)).1.pull e
  have u := h.capacity p
  refine ⟨hi.div u,Series.of_label l ?_⟩
  have q := (hi.mod u (fun _ => Nat.pow_pos hp.out.pos)).mod (l.capacity p)
    (fun _ => Nat.pow_pos hp.out.pos)
  apply q.change
  intro x
  rw [Page.inner,Equiv.apply_symm_apply]
  rfl

end Board
end BOne.Window
