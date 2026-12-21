import Word3.LinkValidate

/-! All predicates in the acceptance test and both high components
of the destination are evaluated from the retrieved input fields. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes
variable {α : Type} [Fact p.Prime] {v : X → ℕ}
  {b : Fixed p k}
  {ids : (x : X) → Fin (a x) → Fin b.batches}
  {R : (x : X) → Shifts.Rows (Fin (a x)) (ell p (d x)) k}
  {g : (x : X) → Name p (d x)} {t : (x : X) → Fin (a x) → Tag k}
  {τ : (x : X) → Origin (d x)}
  {L : (x : X) → AxisLane α p (d x) k (a x) (v x)}

local notation "ad" => (fun x => adapter p b (ids x) (R x) (g x) (t x))

variable (q : (x : X) → Packet b.design (R x) (g x) (t x) α)

local notation "cell" => (fun x => out b (ids x) (R x) (g x) (t x) (L x) (τ x) (q x))

theorem verify_fast (h : Blocks C b ids R g t) (w : Width C d) (wv : Width C v)
    (hr : FieldReads C (a:=a) (d:=d) (v:=v) (fun x => (L x).z (q x).1.1.1))
    (hy : FieldReads C (a:=a) (d:=d) (v:=v) (fun x => (L x).y (q x).1.2))
    (hx : FieldReads C (a:=a) (d:=d) (v:=v) (fun x => (L x).x (q x).2.1))
    (ht : Series C τ) (hg : Series C g)
    (hs : Series C (N:=fun x => ell p (d x)) (fun x => fixedBits (g x) (q x).1.1.2))
    (hu : Series C (N:=fun x => ell p (d x)) (fun x => freeBits (g x) (q x).2.2.1))
    (hf : Series C (N:=a) (fun x => Loose b.design (R x) (g x) (t x) (q x).2.2.2)) :
    Series C (N:=d) (fun x => (cell x).2.1) ∧
    Series C (N:=a) (fun x => (cell x).2.2) ∧
    Tests C (fun x => verify b (ids x) (R x) (g x) (t x) (L x) (τ x) (q x)) := by
  let row := fun x => lock ((L x).z (q x).1.1.1)
  let rightPart := fun x => ((L x).y (q x).1.2).1.2
  let mark := fun x => old b (ids x) (R x) (g x) (t x) (L x) (q x)
  let alt := fun x => advance b (R x) (g x) (mark x)
  let z := fun x => name (g x) (q x)
  have hn : Series C z :=
    combined (p:=p) (d:=d) (g:=g) (m:=fun x => (q x).1.1.2)
      (u:=fun x => (q x).2.2.1) hs hu
  have hm : Series C mark := prev_word (p:=p) (q:=row) (v:=rightPart)
    (u:=fun x => (q x).2.2.2) hr.hi hr.mid hy.hi h hf
  have ha : Series C alt := advance_eval h hm
  have eo := entries_eval (p:=p) (b:=b) h.idx hm
  have en := entries_eval (p:=p) (b:=b) h.idx ha
  have e : Series C (N:=d) (fun x => (cell x).2.1) :=
    first_direct (p:=p) (d:=d) ht hr.direct hn
  have f : Series C (N:=a) (fun x => (cell x).2.2) :=
    plus_series hr.hi (eo.map (fun u => u.2.2))
  refine ⟨e,f,?_⟩
  have old_valid := direct_valid (p:=p) (d:=d) w ht hn
  have new_name := plus_series hn hg
  have new_valid := direct_valid (p:=p) (d:=d) w ht new_name
  have readAt := at_eval (p:=p) (b:=b) h.width h.idx hm
    (frame_eval (q:=row) hr.hi hr.mid f)
  have provider := active_eval (p:=p) (b:=b) h.width ha
  have free := loose_eval h (u:=fun x => (q x).2.2.2) hf ha
  have x1 := Series.equal w hx.direct e
  have x2 := Series.equal h.width hx.hi (first_eval en)
  have y1 := Series.equal w hy.direct (direct_right e (direct_dig (p:=p) (d:=d) ht new_name))
  have y2 := Series.equal h.width hy.hi (neg_series (en.map (fun u => u.2.2)))
  have band := Series.equal h.width (plus_series hx.mid hy.mid) (provider_band en)
  have tail := Series.equal wv (plus_series hx.tail hy.tail) hr.tail
  have indexed := (x1.and x2).and ((y1.and y2).and (band.and tail))
  have term := new_valid.and (provider.and indexed)
  apply (old_valid.and (readAt.and (term.and free))).change
  intro x
  simp only [verify,Probe.Term,Indexed,Prod.ext_iff]
  rfl

end Word3.Probe.Link
