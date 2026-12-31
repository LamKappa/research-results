import BOne.Update

/-! Array initialisation, one update per record, and optional
nonuniform body costs. N can be zero even if the layout is nonempty. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace BOne.Update.Schedule
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {N M B L : X → ℕ}
  (S : Schedule N M) (F : Fill.Free C B M)

theorem writes (hb : NatFast C B)
    (go : NatFast (S.stage F) (fun j => (S.place j).val))
    {fee : Tour.Index N → ℕ} (val : Linear (S.stage F) fee S.value) :
    Does (S.stage F) fee (S.scan F).next := by
  have r := Does.write (S.address F hb go) val (fun h => S.within F h)
  apply r.imp_room
  intro j D m y h room v
  exact S.advance F h v (room.trans (F.place h.1.data).1)

theorem put (start : Does C M (Fill.Done C B S.empty))
    (run : Does (initial C B S F) L (fun x D m => State C B S x D m 0)) :
    Does C (fun x => M x+L x) (Fill.Done C B S.last) := by
  refine start.seq run (fun _ => rfl) (fun _ => rfl) (fun _ h => ⟨h.1,h.2.2⟩) ?_
  intro x D m y z _ h g
  exact ⟨g.data,fun j l r => (g.frame j l r).trans (h.2.1 j l r),g.table⟩

theorem baseCtx : Embeds (initial C B S F) C id :=
  ⟨fun _ => rfl, le_rfl,fun _ => rfl,fun h => h.1⟩

theorem generate (hb : NatFast C B) (hm : NatFast C M) (hn : NatFast C N)
    (empty : Fill.Local C M S.empty)
    (go : NatFast (S.stage F) (fun j => (S.place j).val))
    (val : Linear (S.stage F) (fun j => L j.1.1) S.value) :
    Does C (fun x => M x+N x*(L x+1)) (Fill.Done C B S.last) :=
  S.put F (Fill.start F hb hm empty)
    ((S.scan F).fixed (L:=L) ((S.baseCtx F).nat hn) (S.writes F hb go val))

theorem fast (hb : NatFast C B) (hm : NatFast C M) (hn : NatFast C N)
    (empty : Fill.Local C M S.empty)
    (go : NatFast (S.stage F) (fun j => (S.place j).val))
    (val : Ram.Fast (S.stage F) S.value) :
    Does C (fun x => M x+N x) (Fill.Done C B S.last) :=
  (S.generate (L:=fun _ => 0) F hb hm hn empty go (val.linear _)).widen (by simp)

theorem variable_price (hb : NatFast C B) (hm : NatFast C M) (hn : NatFast C N)
    (empty : Fill.Local C M S.empty)
    (go : NatFast (S.stage F) (fun j => (S.place j).val))
    {fee : X → ℕ → ℕ}
    (val : Linear (S.stage F) (Tour.paid N fee) S.value) :
    Does C (fun x => M x+Tour.volume (fee x) (N x)) (Fill.Done C B S.last) :=
  S.put F (Fill.start F hb hm empty)
    ((S.scan F).run (cost:=fee) ((S.baseCtx F).nat hn) (S.writes F hb go val))

end BOne.Update.Schedule
