import BOne.FindFlags
import Word3.LinkDigits
import Word3.SeriesJoin

/- Adapted from Word3/ResolveSeries.lean in W1 for the B1 integer design. -/

/-! Decode the packed big-endian rank outputs, then reassemble the
    low vector in its actual order (tail prefix, middle suffix). -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

variable {X : Type} {C : Context X} {H L M U D : X → ℕ}
variable {V : X → View T w}

structure Fields (C : Context X) (p : ℕ) (H L : X → ℕ)
    (value : (x : X) → Rank.Dig p (H x) × Rank.Dig p (L x)) : Prop where
  high : Series C (fun x => (value x).1)
  low : Series C (fun x => (value x).2)

omit [Fact p.Prime] in
theorem Fields.change {v u : (x : X) → Rank.Dig p (H x) × Rank.Dig p (L x)}
    (h : Fields C p H L v) (he : ∀ x, v x=u x) : Fields C p H L u :=
  (funext he : v=u) ▸ h

private theorem assemble_low {d h l t : ℕ} (P : Rank.Plan p d h (l+t)) (z : Rank.Dig p d) :
    Series.resize (Nat.add_comm t l)
      (Fin.append (Rank.tailMap l t P z) (Rank.middleMap l t P z)) = P.low z := by
  funext i
  by_cases hi : i.val < t
  · let j : Fin t := ⟨i.val,hi⟩
    have e : Fin.cast (Nat.add_comm t l).symm i = j.castAdd l := Fin.ext rfl
    rw [Series.resize,e,Fin.append_left]
    exact congrArg (P.low z) (Fin.ext rfl)
  · let j : Fin l := ⟨i.val-t,by omega⟩
    have e : Fin.cast (Nat.add_comm t l).symm i = Fin.natAdd t j :=
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt hi)).symm
    rw [Series.resize,e,Fin.append_right]
    exact congrArg (P.low z) (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt hi)))

theorem form_fields (P : (x : X) → Rank.Plan p (D x) (H x) (L x+M x))
    (z : (x : X) → Rank.Dig p (D x)) (hm : Width C M)
    (hh : Series C (N:=H) (fun x => (P x).high (z x)))
    (hl : Series C (N:=L) (fun x => Rank.middleMap (L x) (M x) (P x) (z x)))
    (ht : Series C (N:=M) (fun x => Rank.tailMap (L x) (M x) (P x) (z x))) :
    Fields C p H (fun x => L x + M x) (fun x => (P x).full (z x)) :=
  ⟨hh,((ht.append hl hm.read).cast (n:=fun x => L x+M x)
    (fun _ => Nat.add_comm ..)).change (fun _ => assemble_low _ _)⟩

theorem packed_read {v : (x : X) → Rank.Dig p (H x)}
    (hw : Width C H) (hu : NatFast C U)
    (hr : ∀ {x D m}, C.ready x D m → U x < D.words ∧ m (U x) = ↑(Rank.Packed.pack (v x))) :
    Series C v :=
  Probe.Link.projection hw (NatFast.load hu hr
    ((hw.short.pow p).of_le (fun _ => (Rank.Packed.pack_lt _).le)))

namespace Reads
variable (r : Reads C V)
include r

theorem first : NatFast C (fun x => (V x).start) :=
  (r.source.nat (Setup.ranks_read T w)).add
    ((NatFast.const _ (Rank.Deploy.reps BOne.Size.order)).add ((NatFast.const _ 3).mul r.n))

theorem stop {x : X} {D : Device} {m : Store} (hr : C.ready x D m) :
    (V x).start + 4*(V x).N ≤ D.words := by
  rw [(V x).upper]
  exact (Setup.coeff_le _).trans (r.source.ready hr).space

theorem fields_of (P : (x : X) → Rank.Plan p ((V x).d+1) (V x).h ((V x).l+(V x).t))
    (hp : ∀ {x D m}, C.ready x D m → (V x).J.Labels (V x).J.l (V x).J.t
      ((V x).castPlan (P x)) (Relocate.view (Setup.ranks (V x).u) m))
    {i : (x : X) → Fin (V x).N} (hi : NatFast C (fun x => (i x).val)) :
    Fields C p (fun x => (V x).h) (fun x => (V x).low)
      (fun x => (P x).full ((V x).vec (i x))) := by
  refine form_fields (D:=fun x => (V x).d+1) (L:=fun x => (V x).l) (M:=fun x => (V x).t)
    P (fun x => (V x).vec (i x)) r.tail ?_ ?_ ?_
  · apply packed_read r.high (r.first.add hi)
    intro x D m h
    have g := r.stop h
    exact ⟨by have := (i x).isLt;omega,((V x).base_codes (P x) (hp h) (i x)).1⟩
  · apply packed_read r.middle ((r.first.add r.raw.all).add hi)
    intro x D m h
    have g := r.stop h
    refine ⟨?_,((V x).base_codes (P x) (hp h) (i x)).2.1⟩
    change (V x).start + (V x).N + (i x).val < D.words
    have := (i x).isLt;omega
  · apply packed_read r.tail ((r.first.add ((NatFast.const C 2).mul r.raw.all)).add hi)
    intro x D m h
    have g := r.stop h
    refine ⟨?_,((V x).base_codes (P x) (hp h) (i x)).2.2⟩
    change (V x).start + 2*(V x).N + (i x).val < D.words
    have := (i x).isLt;omega

end Reads

namespace View

variable (v : View T w)

def LabelsOf (P : Rank.Plan p (v.d+1) v.h v.low) (r : Store) :=
  v.J.Labels v.J.l v.J.t (v.castPlan P) (Relocate.view (Setup.ranks v.u) r)

def agrees (P : Rank.Plan p (v.d+1) v.h v.low) :=
  (∀ r, v.available r → v.LabelsOf P r) ∧
  (∀ i : Fin v.inst.a, P.full (v.vec (Fin.castAdd v.inst.c (Fin.castAdd v.inst.b i))) =
    v.tags.left (v.inst.A i)) ∧
  (∀ i : Fin v.inst.b, P.full (v.vec (Fin.castAdd v.inst.c (Fin.natAdd v.inst.a i))) =
    v.tags.right (v.inst.B i)) ∧
  (∀ i : Fin v.inst.c, P.full (v.vec (Fin.natAdd (v.inst.a+v.inst.b) i)) =
    v.tags.target (v.inst.C i))

theorem agreement : v.agrees v.plan :=
  ⟨fun _ hr => hr.1,v.left,v.right,v.target⟩

end View
end BOne.Resolve
